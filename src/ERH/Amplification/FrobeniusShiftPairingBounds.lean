module

public import ERH.Amplification.DivisorResidueSlopeBounds

/-! Bounds Frobenius shift and place pairings and controls coordinate profile masses by reduced splice pairings using independent modular shear updates. -/

section
@[expose] public section

noncomputable section

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations
  ShuktaAnalysis ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped BigOperators NumberField NNReal

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open Classical Real in
/-- For the identity automorphism, suitable exponent thresholds give the place pairing bound for the prescribed weight family. -/
theorem exists_identity_place_pairing_bound (hH : HasStepDigitPatternLifts L) : ∃ localPairingThreshold : ℕ, 10 ≤ localPairingThreshold ∧ ∀ c₂ : ℕ, localPairingThreshold ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
      σ = 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero; ∀ p (hp : p ∈ Ps),
      frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤ frobeniusPairingError sc g iA Θ s p := by
  obtain ⟨l, h1, hG⟩ := FrobeniusPairingComparison.exists_identity_local_pairing_threshold hH
  refine ⟨l, h1, fun c₂ hc2 cF hcF ↦ ?_⟩
  obtain ⟨a, hG⟩ := hG c₂ hc2 cF hcF
  obtain ⟨b, hN⟩ := FrobeniusPairingComparison.frobenius_pairing_bound_of_identity (L := L) c₂ cF
  refine ⟨a + b + 10, fun c hc ↦ ?_⟩
  intro w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hC hsig U p hp
  letI := U.lv.stageModulusNeZero
  have hT := sc.hundred_le_scale
  let T := sc.T
  let b0 := g.β
  have h1 : (1 : ℝ) ≤ T := by linarith
  have hb := g.base_scale_pos
  have hb' : T ^ 10 ≤ b0 := (pow_le_pow_right₀ h1 (by omega)).trans hC.scale_capacity_bound.1.2.2.2.1
  have hE : T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [U.inner.1.2.2.2.2, two_mul, zpow_neg, zpow_ofNat, ← pow_mul]
    refine add_le_add ?_ $ inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
    rw [mul_comm, ← le_div_iff₀ (by positivity), sqrt_le_left (by positivity), div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have : b0 * T * (2 * (T ^ 3)⁻¹) + 2 * T ^ 3 ≤ b0 / T := by
    field_simp
    nlinarith [pow_le_pow_right₀ h1 (show 5 ≤ 10 by decide), mul_le_mul_of_nonneg_left hT hb.le]
  have hX := (locally_uniform_pi_iff (E := fun α o ↦ (X α o, V α o))).1 hC.unitIntervalMeasure
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = g.β * sc.T := ⟨⟨_, by positivity⟩, rfl⟩
  have hm0 := ne_of_gt $ NNReal.coe_pos.1 (by rw [hm]; positivity)
  have hst : (fun α ↦ (s α p).toNNReal) = m • fun α ↦ (s α p).toNNReal / m := funext fun α ↦ (mul_div_cancel₀ _ hm0).symm
  have hL := hG c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hC hsig U p hp (fun α ↦ (s α p).toNNReal / m) fun α ↦
    div_le_one_of_le₀ (toNNReal_le_iff_le_coe.2 (hm ▸ (hC.weights α p).2)) (by positivity)
  have hE' : ∀ t, fiberResidueSplice w p U.lv.extendedSamples Sum.inl t = spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (X α)) t :=
    fun t ↦ congrArg (spliceConfig (w.A.res p.1.P) · t) (funext fun α ↦ by rw [U.lv.extended_samples_inl_eq]; rfl)
  rw [hE', FrobeniusPairingComparison.residue_quotient_card_eq_prime p fun a ↦ by simpa [hsig] using (hC.natPrimeFactorSet p hp).1 a] at hL
  have hsum : (m : ℝ) * ∑ α, (((s α p).toNNReal / m : ℝ≥0) : ℝ) * log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [← mul_assoc, ← NNReal.coe_mul, mul_div_cancel₀ _ hm0, coe_toNNReal _ (hC.weights α p).1]
  have hy : radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples).centerBySlopeMoment ≤ sc.T ^ 3 :=
    (ValuedFiltration.centered_norm_le_norm (RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass) _).trans
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith [hN c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hC hsig U]))
  simp only [frobeniusPairingError, mul_add, Finset.sum_add_distrib]
  have hZ : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * log (g.β * sc.T) * g.β * exp (iA α * g.η) / (p.1.P : ℕ)) :=
    Finset.sum_nonneg fun α _ ↦ by
      have := (hC.weights α p).1
      have := g.log_step_pos
      have := log_nonneg $ one_le_mul_of_one_le_of_one_le ((one_le_pow₀ h1).trans hb') h1
      positivity
  rw [Finset.sum_add_distrib] at hZ
  linarith [FrobeniusPairingComparison.frobenius_pairing_preparatory_bounds w sc g σ κ iA tileEnd S q J Θ X V Ps s hC U p,
    FrobeniusPairingComparison.local_residue_splice_pairing_upper w p X (locally_uniform_pi_iff.2 ⟨fun α ↦ (hX.1 α).joint_uniform_fst,
      jointly_indep_comp hX.2 fun α (x : modularBasisCoordinates w.D (q α) × Θ α) ↦ x.1⟩) (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) _ _ _ hst,
    mul_le_mul_of_nonneg_left hL m.coe_nonneg, mul_le_mul hm.le hE (by rw [U.inner.1.2.2.2.2]; positivity) (by positivity)]



private theorem primeDvdSquare {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {b : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g b σ p κ) : liftedRationalPrime p ∣ K.Γ ^ 2 := by
  obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
  rw [hk]
  refine dvd_pow (dvd_pow_self _ ?_) two_ne_zero
  rintro rfl
  have h := K.cube_scale_le_rounding_parameter
  simp [hk] at h
  exact h.not_gt $ one_lt_pow₀ (by nlinarith [K.outer_scale_ge_hundred, (CoordinateContraction.scale_and_basis_bounds_of_context K).1]) (by decide)

namespace NontrivialShearComparison

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

theorem radial_norm_smul (W : FilteredSubspaceSystem L) (g : DigitRenamingGroup) (y : W.M.F) : radialNorm (g • y) = radialNorm y :=
  (congrArg (dist _) (digit_smul_zero g).symm).trans (dist_smul g y 0)

theorem scaled_pow_ratio_le_inv_pow_fifty {x β : ℝ} (C : ℝ) (s r t k : ℕ) (hx : 100 ≤ x) (hβ : 0 ≤ β) (ht : t = s + 50 + r := by rfl)
    (hC : 6 * C ≤ 100 ^ k := by norm_num) (hk : k ≤ r := by norm_num) : C * β * x ^ s * (x ^ t)⁻¹ ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  have : 0 < x := by linarith
  rw [mul_inv_le_iff₀ (by positivity), pow_add, pow_add]
  have := mul_le_mul_of_nonneg_left ((hC.trans (pow_le_pow_right₀ (by norm_num) hk)).trans (pow_le_pow_left₀ (by norm_num) hx r)) (by positivity : 0 ≤ β * x ^ s)
  have : β * (x ^ 50)⁻¹ / 6 * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r / 6 := by field_simp
  linarith

open Real in
theorem exists_zero_one_residue_pairing_le {sp : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli}
    (FF : ProjectiveNodePackage sp ∅) (B : ℝ) (hT : sc.T = B ^ 30) (hB : 100 ≤ B) (hβ : B ^ 39 ≤ g.β) (hlb : log g.β ≤ sc.T) (p : LiftedFiltration L)
    (z : w.W.M.F) (hz : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData z) (hzn : radialNorm z ≤ g.β * B ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * liftedRationalPrime p * g.β * sc.T ^ 2 →
      dist (((FF.k : ℝ≥0))⁻¹ • (FF.D.divisorFiltration.evaluationFiber (((u : 𝓞 L) : L), 1)).centerBySlopeMoment) (g.β.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, radialNorm (xs u) ≤ B ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % liftedRationalPrime p = 0 ∧ u₁ % liftedRationalPrime p = 1 ∧ (u₀ : ℝ) ≤ 8 * liftedRationalPrime p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * liftedRationalPrime p * g.β * sc.T ^ 2 ∧
      (w.toPlaceEmbedding p).b (xs u₀) ((w.toPlaceEmbedding p).centeredFiltrationLift z) ≤ (w.toPlaceEmbedding p).b (xs u₁) ((w.toPlaceEmbedding p).centeredFiltrationLift z) +
        6 * log (8 * g.β * sc.T ^ 2) * max sp.D₁ 0 / g.β + g.β * (B ^ 50)⁻¹ / 2 := by
  let P := w.toPlaceEmbedding p
  let D0 := FF.D.divisorFiltration
  let b := g.β
  let T := sc.T
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hT1 := hT ▸ one_le_pow₀ hB1
  have hb : 0 < b := g.base_scale_pos
  have ha : 1 ≤ b * T ^ 2 := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hB1).trans hβ) (one_le_pow₀ hT1)
  obtain ⟨n, hn0, hnb, hnd⟩ := GaussianPlaceApproximation.exists_bounded_local_point_of_replication w.toNumberFieldLocalShuktaData p hz
    (a := (b * T ^ 2).toNNReal) (toNNReal_pos.2 (by linarith))
  rw [coe_toNNReal _ (zero_le_one.trans ha)] at hnb hnd
  set D := 4 * radialNorm z ^ 2 / (b * T ^ 2) with hDdef
  have hD : D ≤ 4 * b * B ^ 6 * (B ^ 60)⁻¹ := by
    rw [hDdef, show T = B ^ 30 from hT]
    field_simp
    nlinarith [pow_le_pow_left₀ (radial_norm_nonneg z) hzn 2]
  have hD3 : D ≤ b * B ^ 3 := hD.trans (by
    field_simp
    linarith [le_self_pow₀ hB1 (show 57 ≠ 0 by decide)])
  have hno : dist n ShiftedLatticeFiltration.o ≤ 2 * (b * B ^ 3) := by
    linarith [dist_triangle n (P.centeredFiltrationLift z) ShiftedLatticeFiltration.o, P.dist_centered_lift_origin z,
      ValuedFiltration.centered_norm_le_norm P.total_valuation_eq_one z]
  obtain ⟨K, hK0, hK2⟩ := exists_nat_pow_near (show 1 ≤ 4 * (b * T ^ 2) by linarith) one_lt_two
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hK2; linarith)
  obtain ⟨ib, hib⟩ := EvenOddDecomposition.exists_integral_subspace_lift_of_place $ w.unitPaddedProduct p
  have hPp := p.1.P.2
  obtain ⟨j0, hj0, j1, hj1, hDS⟩ := EvenOddDecomposition.exists_progression_pairing_comparison P ib (hib Unit) hPp
    (w.unitPaddedProduct p).has_prime_shift_action hK1 n hn0 hnb (by linarith) D0 0 1
  have e : ∀ u : ℕ, D0.evaluationFiber (((u : ℤ) : L), 1) = D0.evaluationFiber (((u : 𝓞 L) : L), 1) := fun u ↦ by simp
  rw [show (0 : ℤ) + liftedRationalPrime p * j0 = ((liftedRationalPrime p * j0 : ℕ) : ℤ) by push_cast; ring,
    show (1 : ℤ) + liftedRationalPrime p * j1 = ((1 + liftedRationalPrime p * j1 : ℕ) : ℤ) by push_cast; ring, e, e] at hDS
  have hP1 : (1 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast hPp.one_lt.le
  have hu : ∀ j < 2 ^ (K - 1), ((1 + liftedRationalPrime p * j : ℕ) : ℝ) ≤ 8 * liftedRationalPrime p * b * T ^ 2 := fun j hj ↦ by
    have : (j : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast Nat.lt_iff_add_one_le.mp (hj.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le K 1)))
    push_cast
    linarith [mul_le_mul_of_nonneg_left (this.trans hK0) (by positivity : (0 : ℝ) ≤ liftedRationalPrime p), mul_le_mul hP1 ha zero_le_one (by positivity)]
  have hu0 := (Nat.cast_le.2 (Nat.le_add_left _ 1)).trans (hu j0 hj0)
  have hk : (T ^ 60 : ℝ) ≤ FF.k := by rw [FF.hk]; exact Nat.le_ceil _
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) m, P.b (ξ • y) m = ξ * P.b y m := fun ξ y m ↦ by
    simpa using P.busemann_scale_translate ξ 0 y m
  have hc : ∀ (y : w.W.M.F) m, P.b y.centerBySlopeMoment m = P.b y m := fun y m ↦ by
    have h' := P.busemann_scale_translate 1 (-y.slopeMoment) y m
    rwa [one_smul, NNReal.coe_one, one_mul] at h'
  have hR : ∀ u : ℕ, |P.b (xs u) n - P.b (xs u) (P.centeredFiltrationLift z)| ≤ 2 * B ^ 3 * D := fun u ↦
    (P.abs_local_pairing_sub_le_point_dist (xs u) hn0 (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero _ z)).trans (by have := hxn u; gcongr)
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * liftedRationalPrime p * b * T ^ 2 →
      |P.b (xs u) n - b⁻¹ * ((FF.k : ℝ)⁻¹ * P.b (D0.evaluationFiber (((u : 𝓞 L) : L), 1)) n)| ≤
        2 * (B ^ 270)⁻¹ * (2 * (b * B ^ 3)) := fun u hu ↦ by
    have h := P.abs_local_pairing_sub_le_filter_dist (xs u)
      ((b.toNNReal)⁻¹ • (((FF.k : ℝ≥0))⁻¹ • (D0.evaluationFiber (((u : 𝓞 L) : L), 1)).centerBySlopeMoment)) hn0
    rw [hbs, hbs, hc, NNReal.coe_inv, coe_toNNReal _ hb.le, NNReal.coe_inv, NNReal.coe_natCast] at h
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ zero_le_two) hno dist_nonneg (by positivity))
    rw [← inv_smul_smul₀ (by simpa using hb : b.toNNReal ≠ 0) (xs u), MetricCone.dist_smul_eq_mul_dist, dist_comm, NNReal.coe_inv,
      coe_toNNReal _ hb.le]
    exact (mul_le_mul_of_nonneg_left (hxs u hu) (by positivity)).trans_eq $ by have := g.base_scale_pos; simp only [b, hT]; field_simp
  have hLog : 4 * ((K : ℝ) + 1) ≤ 6 * log (8 * b * T ^ 2) := by
    have h2 := log_le_log (by positivity) (show (2 : ℝ) ^ (K + 1) ≤ 8 * b * T ^ 2 by rw [pow_succ]; linarith)
    rw [log_pow] at h2
    push_cast at h2
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : (0 : ℝ) ≤ K + 1)]
  have hLT : log (8 * b * T ^ 2) ≤ 4 * T := by
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hb.ne', log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num), log_le_sub_one_of_pos (show (0 : ℝ) < T by linarith), sc.hundred_le_scale]
  have hNP : b⁻¹ * ((FF.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * D0.degreeDefect)) ≤
      6 * log (8 * b * T ^ 2) * max sp.D₁ 0 / b + 24 * b * B ^ 30 * (B ^ 900)⁻¹ := by
    have hk0 : (FF.k : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hk).ne'
    calc _ ≤ b⁻¹ * ((FF.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((FF.k : ℝ) * max sp.D₁ 0 + FF.err))) := by
          gcongr
          linarith [FF.degree_le_of_approximation_transfer, mul_le_mul_of_nonneg_left (le_max_left sp.D₁ 0) (Nat.cast_nonneg FF.k : (0 : ℝ) ≤ FF.k)]
      _ = 4 * ((K : ℝ) + 1) * max sp.D₁ 0 / b + 4 * ((K : ℝ) + 1) * FF.err / (b * FF.k) := by field_simp
      _ ≤ _ := add_le_add (by have := le_max_right sp.D₁ 0; gcongr) ((div_le_div₀ (by positivity) (mul_le_mul (by linarith : 4 * ((K : ℝ) + 1) ≤ 24 * T)
          FF.card_mul_inv_T_pow_five_le FF.err_nonneg (by positivity)) (by positivity) (mul_le_mul_of_nonneg_left hk hb.le)).trans_eq (by simp only [b, T, hT]; field_simp))
  refine ⟨liftedRationalPrime p * j0, 1 + liftedRationalPrime p * j1, Nat.mul_mod_right _ _, by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hPp.one_lt, hu0, hu j1 hj1, ?_⟩
  · linarith [abs_le.1 (hR (liftedRationalPrime p * j0)), abs_le.1 (hR (1 + liftedRationalPrime p * j1)), abs_le.1 (hL _ hu0), abs_le.1 (hL _ (hu j1 hj1)), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDS (by positivity : (0 : ℝ) ≤ (FF.k : ℝ)⁻¹)) (by positivity : (0 : ℝ) ≤ b⁻¹),
      mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 4 * B ^ 3),
      scaled_pow_ratio_le_inv_pow_fifty 16 9 1 60 1 hB hb.le, scaled_pow_ratio_le_inv_pow_fifty 8 3 217 270 2 hB hb.le,
      scaled_pow_ratio_le_inv_pow_fifty 24 30 820 900 2 hB hb.le]

end NontrivialShearComparison

theorem step_window_of_tower_transition {g : IsScaledIntegral} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi b : ℝ} (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi) (hhi : hi ≤ lo ∨ hi ≤ b) :
    IsProfileDropAtAutomorphism (g := g) a x y τ lo b := by
  obtain ⟨A, B, e, f, g', u, d⟩ := h
  refine ⟨A, B, e, f, g', u, fun i ↦ ⟨(d i).1, (d i).2.1, (d i).2.2.1, fun h ↦ ?_⟩⟩
  obtain ⟨l, r⟩ := (d i).2.2.2 h
  rcases hhi with h | h
  · exact absurd (r.trans (h.trans l)) (not_le.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by push_cast; nlinarith [g.log_step_pos])) g.base_scale_pos))
  exact ⟨l, r.trans h⟩

open Real in
set_option maxHeartbeats 800000 in
theorem limitComparison (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError), realizationError ≤ (sc.T ^ 5)⁻¹ →
      K.AreFrobeniusProfilesAdmissible coordinateModuli a → (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4 →
    ∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun o γ ↦ X γ o) → radialNorm (Λ.toRealCoordinates X) ^ 2 ≤ comparisonBase ^ 6 →
    ∀ (x y : ν) (lo hi lam : ℝ), x ≠ y → σ ≠ 1 → comparisonBase ^ 39 ≤ g.β → IsProfileDropAtAutomorphism (g := g) a x y σ lo hi → g.β ≤ lo →
      hi ≤ lam → 0 ≤ lam → K.IsStrongFrobeniusModulus (coordinateModuli y) → (coordinateModuli y : ℝ) * K.Γ ≤ coordinateModuli x → (Fintype.card w.D : ℝ) * log (coordinateModuli x) ≤ comparisonBase →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ α₀ : κ, pos α₀ = x → y ∉ Set.range pos →
    ∀ s : κ → ℝ≥0, (∀ α, (s α : ℝ) ≤ g.β * comparisonBase) →
      (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) (localResidueSplicePoint w p X pos s) ≤
        (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) (localResidueSplicePoint w p X (Function.update pos α₀ y) s) +
          16 * log (g.β * comparisonBase ^ 61) * lam + g.β * comparisonBase ^ (-50 : ℤ) := by
  obtain ⟨cs, hcs⟩ := exists_divisor_interpolation_data hH
  refine ⟨max 1000 cs, le_max_left _ _, ?_⟩
  rintro c hc cF hcF w sc g B σ p κ _ _ K ν _ _ cm _ a _ Λ _ hK hnu X hX hPhi x y lo hi lam hxy _ hb3 hW hlo hhi hl ⟨hR0, hRd, -, hRL⟩ hQ _ pos hpos A hA hy s hs
  classical
  obtain ⟨h1000, hcs'⟩ := max_le_iff.1 hc
  have hS := K.scale_capacity_bound
  have hB := K.outer_scale_ge_hundred
  have hT := K.T_eq
  let b := g.β
  let T := sc.T
  have hT1 : (1 : ℝ) ≤ T := by linarith [sc.hundred_le_scale]
  have hTc := hS.1.2.2.2.1
  have hb1 := (one_le_pow₀ hT1).trans hTc
  have hbT := one_le_mul_of_one_le_of_one_le hb1 hT1
  have hXg := (locally_uniform_pi_iff.1 hX).1
  have hXY := UniformCoordinatePairs.uniform_pair_of_distinct_coordinates X hX hxy
  have hD := Fintype.card_pos_iff.2 (w.binaryFormBasisPolynomial 1).index_nonempty
  have hP2 : 2 ≤ liftedRationalPrime p := p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ liftedRationalPrime p := by norm_num; omega
  have hPB := K.prime_pow_basis_card_le_scale
  have hPB' : (liftedRationalPrime p : ℝ) ≤ B := (le_self_pow₀ hP1 hD.ne').trans hPB
  have hCS : (Fintype.card w.D : ℝ) ≤ B := le_trans (by exact_mod_cast (Nat.lt_pow_self hP2).le) hPB
  have hG := K.cube_scale_le_rounding_parameter
  have hbB : b * B ≤ K.Γ := (le_self_pow₀ (by nlinarith) (by norm_num)).trans hG
  have hbG : b ≤ K.Γ := by nlinarith
  have hby : b ≤ cm y := hbG.trans ((le_self_pow₀ (hb1.trans hbG) two_ne_zero).trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hR0) hRd))
  have hBT : B ≤ sc.T := hT ▸ le_self_pow₀ (by linarith) (by norm_num)
  have hlb : log b ≤ T := by
    have := le_mul_of_one_le_left (log_nonneg (by linarith : (1:ℝ) ≤ cm y)) (Nat.one_le_cast.2 hD)
    linarith [log_le_log (by linarith) hby]
  obtain ⟨sp, hF⟩ := CoordinateContraction.exists_contracted_profile K hcF (by omega) hK (by linarith) hX hxy ((mul_le_mul_of_nonneg_left (hTc.trans hbG) (Nat.cast_nonneg _)).trans hQ) σ le_rfl (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hT1))
    (CoordinateContraction.interlacing_of_step_window hW) (CoordinateContraction.weight_gap_bounds_of_step_window hW hT1 hlo le_rfl (Or.inr rfl)) (CoordinateContraction.weights_eq_off_aut_of_step_window hW)
  obtain ⟨-, hsb, hWI, -, -, hSU, -⟩ := id hF
  let FF : ProjectiveNodePackage sp ∅ := { (hcs w sc g (hS.mono w hcs') _ Unit _ _ _ _ { sp with coord_modulus_bounds := fun γ ↦ ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbT hcs') (pow_nonneg (by linarith [sc.seven_le_upperY]) _)).trans (sp.coord_modulus_bounds γ).1, (sp.coord_modulus_bounds γ).2⟩, base_modulus_N_bounds := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 hcs') (Nat.cast_nonneg _)).trans sp.base_modulus_N_bounds.1, sp.base_modulus_N_bounds.2⟩ } ∅ (by simp)).some with }
  choose G e1 e2 e3 using ShearEquivariance.exists_action_realizing_shear w X hX hxy
  let sh := fun u : ℤ ↦ w.translateBasisVariable 1 (X x) (fun o ↦ (u : 𝓞 L) * w.liftBasisVariable 1 (X y) o)
  let xs := fun u : ℕ ↦ G u • Λ.toRealCoordinates X
  have hN3 : radialNorm (Λ.toRealCoordinates X) ≤ B ^ 3 := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith)
  have hxn : ∀ u, radialNorm (xs u) ≤ B ^ 3 := fun u ↦ (NontrivialShearComparison.radial_norm_smul _ _ _).trans_le hN3
  have hunif (u) : IsLocallyUniform (sh u) := by unfold sh; rw [← e1]; exact (hXg x).renameDigits _
  have htau : ∀ u : ℕ, sp.τ • ((u : ℤ) : 𝓞 L) = ((u : ℤ) : 𝓞 L) := fun u ↦ map_intCast (MulSemiringAction.toRingHom _ _ sp.τ) _
  have hN1 : 1 ≤ liftedRationalPrime p ^ Fintype.card w.D := Nat.one_le_pow _ _ (by omega)
  have hrange := ShearEquivariance.reduced_sample_range_card_le w p
  have hLP : log ((liftedRationalPrime p ^ Fintype.card w.D : ℕ) : ℝ) ≤ B := (log_le_sub_one_of_pos (Nat.cast_pos.2 hN1)).trans (by push_cast; linarith)
  set z := spliceConfig w.W (fun α ↦ reduceModularSample p (X (pos α))) s
  obtain ⟨m, n, hm, hn, hm', hn', hDSI⟩ := NontrivialShearComparison.exists_zero_one_residue_pairing_le FF B hT hB hb3 hlb p z (SelectedResidueSplices.selected_residue_splice_is_replicable w p X hX pos hpos s) (by
      have hsq : sqrt (log ((liftedRationalPrime p ^ Fintype.card w.D : ℕ) : ℝ)) ≤ B := (sqrt_le_sqrt (hLP.trans (by nlinarith) : _ ≤ B ^ 2)).trans_eq (sqrt_sq (by linarith))
      refine (SpliceEntropyBounds.splice_norm_le_weighted_sqrt_log (h := w.toNumberFieldLocalShuktaData) (fun α ↦ reduceModularSample p (X (pos α))) (fun α ↦ (hXg _).1.comp (fun v ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) v))) hN1 (fun α ↦ hrange _ fun o ↦ ⟨_, rfl⟩) s).trans ((Finset.sum_le_card_nsmul _ _ (b * B * B) fun α _ ↦ mul_le_mul (hs α) hsq (sqrt_nonneg _) (by positivity)).trans ?_)
      rw [Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right K.card (by positivity)).trans_eq (by ring)) xs (fun u hu ↦ by
      have := FF.approx_at_finite_point ((u : ℤ) : 𝓞 L) (fun v ↦ by rw [htau]; intro h; have h1 := (FF.nodes_in_neg_interval v).2; have h' : (u : ℤ) = FF.cN v := (by exact_mod_cast h); omega) (by
          rw [show ((((u : ℤ) : 𝓞 L)) : L) = ((u : ℤ) : L) by simp, NumberField.house_intCast]
          simpa using ShearErrorArithmetic.log_one_add_sum_le_add_log hB hT hb1 hlb hP1 hPB' (Nat.cast_nonneg u) hu) (w.liftBasisVariable 1 (sh u)) ((hunif u).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1))) (by
          rw [show sp.V none = w.liftBasisVariable 1 (X x) from hWI ▸ rfl, show sp.V (some (.inr sp.j)) = w.liftBasisVariable 1 (X y) from hSU ▸ rfl]
          exact (ShearEquivariance.int_shear_wrap_prob_le w hXY u).trans (by simpa using (ShearErrorArithmetic.shear_wrap_ratio_le_two_errors hB hT h1000 hTc hS.1.1.2 (by positivity) hCS hP1 hPB' (Nat.cast_nonneg u) hu hG (Nat.cast_nonneg _) hQ).1)) (xs u) (by
          unfold xs
          rw [ShearEquivariance.smul_weight_realization_eq Λ X (Function.update X x (sh u)) hXg _ (fun i ↦ by
            by_cases h : i = x
            · cases h; simp [sh, e1]
            · simp [h, (e3 _ _ h).1])]
          exact CoordinateContraction.realizes_contracted_profile_of_update K hK hX hF Λ (sh u) (hunif u))
      rwa [htau, Int.cast_natCast, hsb] at this) hxn
  let P := w.toPlaceEmbedding p
  have hPIA : ∀ (γ : DigitRenamingGroup) (u t : w.W.M.F),
      P.b (γ • u) (P.centeredFiltrationLift (γ • t)) = P.b u (P.centeredFiltrationLift t) := fun γ u t ↦ by
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, w.toNumberFieldLocalShuktaData.ultralimit_projection_equivariant p γ t, w.toNumberFieldLocalShuktaData.ultralimit_pairing_equivariant p γ u]
  have hL : ∀ (u t t' : w.W.M.F), radialNorm u ≤ B ^ 3 →
      P.b u (P.centeredFiltrationLift t) ≤ P.b u (P.centeredFiltrationLift t') + 2 * B ^ 3 * dist t t' := fun u t t' hu ↦ by
    linarith [(abs_le.1 (P.abs_local_pairing_sub_le_point_dist u (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero _ t) (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero _ t'))).2, mul_le_mul hu (GaussianPlaceApproximation.dist_place_map_le P t t') dist_nonneg (by positivity)]
  let red := fun i ↦ reduceModularSample p (X i)
  let shifted := fun r : ℤ ↦ spliceConfig w.W (Function.update (fun i ↦ red (pos i)) A
    (fun o ↦ p.1.ι (w.liftBasisVariable 1 (X x) o + r * w.liftBasisVariable 1 (X y) o))) s
  let zR := spliceConfig w.W (Function.update (fun i ↦ red (pos i)) A (fun o ↦ red x o - red y o)) s
  set t : ℝ := (B ^ 1000)⁻¹
  set dI : ℝ := ∑ α, (s α : ℝ) * (2 * entropyMismatchRadius t (log ((liftedRationalPrime p ^ Fintype.card w.D : ℕ) : ℝ)))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hd (γ : DigitRenamingGroup) (r : ℤ) (hr : (r.natAbs : ℝ) ≤ 8 * liftedRationalPrime p * b * T ^ 2)
      (hx : renameDigits γ (X x) = sh r) (hf : ∀ i, i ≠ x → renameDigits γ (X i) = X i) :
      dist (γ • z) (shifted r) ≤ dI := by
    unfold z shifted
    rw [ShearEquivariance.smul_splice_config_eq w p _ (fun α ↦ hXg _)]
    refine SpliceEntropyBounds.dist_splice_le_weighted_fano (h := w.toNumberFieldLocalShuktaData) _ _ (fun α ↦ ((hXg _).renameDigits _).1.comp (fun v ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) v)))
      (fun α ↦ ?_) (fun α ↦ hrange _ fun o ↦ ⟨_, rfl⟩) (fun α ↦ hrange _ fun o ↦ ?_) ht0 ht1 (fun α ↦ ?_) s
    · rw [Function.update_apply]; split_ifs
      · exact hXY.1.comp fun v ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) v.1 + r * liftModularBasisVector (w.binaryFormBasisPolynomial 1) v.2)
      · exact (hXg _).1.comp (fun v ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) v))
    · rw [Function.update_apply]; split_ifs <;> exact ⟨_, rfl⟩

    · by_cases h : α = A
      · subst α
        rw [Function.update_self, hA, hx]
        refine (DigitProbability.uniform_event_prob_mono fun o ho he ↦ ho (congrArg p.1.ι he)).trans ?_
        exact (ShearEquivariance.int_shear_wrap_prob_le w hXY r).trans
          (ShearErrorArithmetic.shear_wrap_ratio_le_two_errors hB hT h1000 hTc hS.1.1.2 (by positivity) hCS hP1 hPB' (Nat.cast_nonneg _) hr hG (Nat.cast_nonneg _) hQ).2
      · rw [Function.update_of_ne h, hf _ (fun e ↦ h (hpos (e.trans hA.symm))),
          DigitProbability.eventProb_eq_zero_of_forall_not fun _ e ↦ e rfl]
        exact ht0
  have hdP : dist (G m • z) z ≤ dI := by
    have h := hd (G m) m (by simpa using hm') (e1 m) fun i hi ↦ (e3 m i hi).1
    have he : shifted m = z := by
      unfold shifted z
      rw [show (fun o ↦ p.1.ι (w.liftBasisVariable 1 (X x) o + (m : ℤ) * w.liftBasisVariable 1 (X y) o)) = red (pos A) by
        funext o
        simp [hA, red, reduceModularSample, map_add, map_mul, CharP.cast_eq_mod (primeFieldAlgClosure p.1.P) (liftedRationalPrime p) m, hm],
        Function.update_eq_self]
    rwa [he] at h
  have hdQ : dist ((G n)⁻¹ • z) zR ≤ dI := by
    have h := hd (G n)⁻¹ (-(n : ℤ)) (by simpa using hn') (by simpa [sh] using e2 n) fun i hi ↦ (e3 n i hi).2
    simpa [shifted, map_add, map_mul, CharP.cast_eq_mod (primeFieldAlgClosure p.1.P) (liftedRationalPrime p) n, hn,
      zR, red, reduceModularSample, sub_eq_add_neg] using h
  have c0 := hL (xs m) (G m • z) z (hxn m)
  have c1 := hL (Λ.toRealCoordinates X) ((G n)⁻¹ • z) zR hN3
  have hPAT := ResidueSubtractionPairing.subtracted_splice_pairing_le_replaced w p Λ X hX hxy ((primeDvdSquare K).trans hRd) pos hpos A hA hy s
  unfold xs at c0
  rw [hPIA] at c0
  rw [← hPIA (G n) _ ((G n)⁻¹ • z), smul_inv_smul] at c1
  have hFG : max sp.D₁ 0 / b ≤ lam := by
    have h := CoordinateContraction.integral_gap_le_of_contracted_window hF
      (step_window_of_tower_transition hW (.inr hhi)) ⟨g.base_scale_pos.le.trans hlo, hl⟩
    rw [hsb] at h
    rw [div_le_iff₀ (by linarith), mul_comm lam]
    exact max_le h $ by positivity
  have hk := ShearErrorArithmetic.four_entropy_error_le_half_inv hB (log_nonneg (by exact_mod_cast hN1)) hLP ht0 le_rfl
  have hLPE : 4 * B ^ 3 * dI ≤ b * (B ^ 50)⁻¹ / 2 := by
    have hsum : dI ≤ ∑ _α : κ, b * B * (2 * (2 * (B ^ 375)⁻¹)) :=
      Finset.sum_le_sum fun α _ ↦ mul_le_mul (hs α) (by linarith) (mul_nonneg zero_le_two (sqrt_nonneg _)) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith [mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right K.card (by positivity))) (by positivity : (0 : ℝ) ≤ 4 * B ^ 3),
      NontrivialShearComparison.scaled_pow_ratio_le_inv_pow_fifty 16 5 320 375 2 hB (zero_le_one.trans hb1),
      show 0 ≤ b * (B ^ 50)⁻¹ by positivity]
  have hL2 := ShearErrorArithmetic.log_window_nonneg_and_le hB hT hb1
  have hfin : 6 * log (8 * b * T ^ 2) * max sp.D₁ 0 / b ≤ 16 * log (b * B ^ 61) * lam := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hFG (mul_nonneg (by norm_num) hL2.1)).trans (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hL2.2 hL2.1 (by norm_num)) hl)
  have h2B : (0:ℝ) ≤ 2 * B ^ 3 := by positivity
  rw [zpow_neg, zpow_ofNat]
  dsimp only [localResidueSplicePoint, xs, zR, red, z] at c0 c1 hDSI hPAT ⊢
  linarith only [c0, hDSI, c1, hPAT, hfin, hLPE, mul_le_mul_of_nonneg_left hdP h2B, mul_le_mul_of_nonneg_left hdQ h2B]


theorem frob_stage_index_inj {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} {p : Ps} {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : frobeniusStageIndex (n := n) p j α = frobeniusStageIndex p j' α') :
    j = j' ∧ α = α' := by
  unfold frobeniusStageIndex at h
  split_ifs at h <;> simp at h <;> try grind
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  grind

open Classical in
/-- For a nontrivial automorphism, suitable exponent thresholds give the place pairing bound by comparison through the coordinate tower. -/
theorem exists_nontrivial_place_pairing_bound (hH : HasStepDigitPatternLifts L) : ∃ localPairingThreshold : ℕ, 10 ≤ localPairingThreshold ∧ ∀ c₂ : ℕ, localPairingThreshold ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
      σ ≠ 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero; ∀ p (hp : p ∈ Ps),
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ 0 α)) fun α ↦ (s α p).toNNReal)) ≤
        (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ sc.n α)) fun α ↦ (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * scaledGridLevel g (iA α) / (liftedRationalPrime p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨c0, -, hL⟩ := limitComparison hH
  refine ⟨10 + c0, by omega, fun c2 hc2 cF hcF ↦ ?_⟩
  obtain ⟨c1, h1⟩ := exists_admissible_tower_stage_moduli (L := L) c2 cF
  obtain ⟨c3, h3'⟩ := exists_tower_successive_modulus_gap (L := L) c2 cF
  obtain ⟨c4, h4⟩ := exists_tower_step_window_threshold (L := L) c2 cF
  obtain ⟨c5, h5⟩ := exists_tower_card_le_scale_pow_four (L := L) c2 cF $ by omega
  obtain ⟨c6, h6⟩ := exists_tower_norm_preservation_threshold (L := L) c2 cF $ by omega
  refine ⟨c1 + c3 + c4 + c5 + c6, fun c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hyp hsig U ↦ ?_⟩
  letI := U.lv.stageModulusNeZero
  intro p hp
  have hT := (U.ctx p hp).outer_scale_ge_hundred
  have hb := g.base_scale_pos
  let P : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α ↦ (s α p).toNNReal
  let F : (κ → FrobeniusStageIndex κ Ps sc.n) → ℝ := fun pos ↦
    (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) (localResidueSplicePoint w p U.lv.extendedSamples pos st)
  let E := fun a ↦ 5 * scaledGridLevel g (iA a) / (liftedRationalPrime p : ℝ)
  let Q : κ → ℝ := fun α ↦ 16 * Real.log (g.β * sc.T ^ 61) * (E α) +
    g.β * (sc.T ^ 50)⁻¹
  let tp : ℕ → Finset κ → κ → FrobeniusStageIndex κ Ps sc.n := fun j M α ↦
    if α ∈ M then frobeniusStageIndex P (j + 1) α else frobeniusStageIndex P j α
  have hM : ∀ j < sc.n, ∀ M : Finset κ, F (tp j ∅) ≤ F (tp j M) + ∑ α ∈ M, Q α := by
    intro j hj M
    refine Finset.induction_on M (by simp) fun a M ha ih ↦ ?_
    have hW := (h4 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp hsig a).1 j hj
    have h0 : 0 ≤ E a := by unfold E scaledGridLevel; positivity
    have hW' := step_window_of_tower_transition (b := E a) hW (by
      rcases Nat.eq_zero_or_pos (shearSplitIndex g (iA a) (liftedRationalPrime p)) with h | h
      · left
        rw [h]
        simp [scaledGridLevel]
      · refine .inr ((shear_split_grid_level_bounds g (iA a) (liftedRationalPrime p) ?_).2 h)
        have := (hyp.natPrimeFactorSet p hp).2.2.2 a
        have := Real.one_le_exp $ mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles a).1)) g.log_step_pos.le
        exact_mod_cast (by simp only [liftedRationalPrime]; linarith : (4 : ℝ) ≤ liftedRationalPrime p))
    have hd := hL c2 (by omega) cF hcF _ _ _ _ _ _ _ (U.ctx p hp) _ _ _ _ U.lv.Λ le_rfl (U.stage_profiles_admissible p hp)
      (h5 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U) U.lv.extendedSamples U.lv.extended_samples_uniform_with_side.joint_uniform_fst (h6 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U)
      (frobeniusStageIndex P j a) (frobeniusStageIndex P (j + 1) a) g.β _ (E a)
      (fun h ↦ absurd (frob_stage_index_inj (by omega) (by omega) h).1 (by omega)) hsig (by
        have h3 := (U.ctx p hp).scale_capacity_bound.1.2.2.2.1
        rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
        exact (pow_le_pow_right₀ (by linarith) (by omega)).trans h3) hW' le_rfl le_rfl h0
      (h1 c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp a _) (by exact_mod_cast h3' c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hyp U p hp a j (by omega))
      ((U.stage_profiles_admissible p hp).2 _).2.2 (tp j M) (fun α a' h ↦ by
        simp only [tp] at h
        split_ifs at h <;> exact (frob_stage_index_inj (by omega) (by omega) h).2) a (by simp [tp, ha]) (by
        rintro ⟨α, ha'⟩
        simp only [tp] at ha'
        split_ifs at ha' with h
        · obtain ⟨-, rfl⟩ := frob_stage_index_inj (by omega) (by omega) ha'
          exact ha h
        · exact absurd (frob_stage_index_inj (by omega) (by omega) ha').1 (by omega)) st (fun α ↦ by
        simp only [st, Real.coe_toNNReal']
        exact max_le (hyp.weights α p).2 (mul_nonneg hb.le (by linarith)))
    rw [show (extendScaleGrid g sc.T).β = g.β from rfl, zpow_neg, zpow_ofNat, show Function.update (tp j M) a (frobeniusStageIndex P (j + 1) a) = tp j (insert a M) by
      funext α; by_cases h : α = a <;> simp [tp, Function.update_apply, h]] at hd
    rw [Finset.sum_insert ha]
    simp only [F, Q, E] at ih hd ⊢
    linarith
  have hJ : ∀ j ≤ sc.n, F (tp 0 ∅) ≤ F (tp j ∅) + (j : ℝ) * ∑ α, Q α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h2 := hM j (by omega) Finset.univ
      rw [show tp j Finset.univ = tp (j + 1) ∅ by funext α; simp [tp]] at h2
      push_cast
      linarith [ih (by omega)]
  have h0 := hJ sc.n le_rfl
  simp only [tp, Finset.notMem_empty, ite_false] at h0
  rw [← Finset.mul_sum]
  exact h0


theorem fiber_smul_direction_eq {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (h : FiniteGradedFamilyFiltration M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.evaluationFiber (a • q) = h.evaluationFiber q := by
  apply ValuedFiltration.ext
  funext b
  simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  exact SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ q ha

theorem scaled_norm_sq_sub_errors_le {t a k X N Or T : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X) (hT : 100 ≤ T)
    (h : |N / (k * a) - X| ≤ 2 / T ^ 9) :
    t * X ^ 2 - t * (X + 1) * T ^ (-8 : ℤ) - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - a * (2 / T ^ 9) * N) / (k * a ^ 2) := by
  have hT0 : 0 < T := by linarith
  rw [show T ^ (-8 : ℤ) = T * (1 / T ^ 9) by field_simp, mul_assoc t, ← mul_sub]
  apply le_trans (b := t * ((N / (k * a)) ^ 2 - 2 / T ^ 9 * (N / (k * a))) - t * Or / (k * a ^ 2))
  swap
  · apply le_of_eq; field_simp; ring
  rw [sub_le_sub_iff_right]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [show 2 / T ^ 9 = 2 * (1 / T ^ 9) by ring] at h ⊢
  have he : 1 / T ^ 9 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by linarith))
  have he0 : 0 ≤ 1 / T ^ 9 := by positivity
  generalize 1 / T ^ 9 = e at *
  generalize N / (k * a) = s at *
  obtain ⟨hl, hu⟩ := abs_le.1 h
  nlinarith [mul_nonneg hX (by linarith : 0 ≤ s - X + 2 * e), mul_nonneg he0 (by linarith : 0 ≤ 2 * e - (s - X)), sq_nonneg (s - X), mul_nonneg (mul_nonneg hX he0) (by linarith : (0 : ℝ) ≤ T - 6),
    mul_nonneg he0 (by linarith : 0 ≤ T - 4 * e)]

open Real in
theorem infty_order_error_sum_le {T β a hi θ e : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ θ) (he : e ≤ β ^ 2 * T ^ 30) :
    hi * a * (θ + √T * (4 * T ^ (-9 : ℤ))) + 7 * e ≤ a * (β * T ^ 2) * (θ + T ^ (-8 : ℤ)) := by
  have hT0 : 0 < T := by linarith
  have ha0 := le_trans (by positivity) ha
  have hs : √T * (4 * T ^ (-9 : ℤ)) ≤ T ^ (-8 : ℤ) / 2 := by
    field_simp
    nlinarith [mul_self_sqrt hT0.le, le_sqrt_of_sq_le (show (10 : ℝ) ^ 2 ≤ T by linarith)]
  have h : 14 * (β ^ 2 * T ^ 30) ≤ a * (β * T ^ 2) * T ^ (-8 : ℤ) := by
    calc
      _ ≤ T ^ 24 * (β ^ 2 * T ^ 30) := by gcongr; linarith [le_self_pow₀ (by linarith : 1 ≤ T) (by decide : 24 ≠ 0)]
      _ = T ^ 60 * β * (β * T ^ 2) * T ^ (-8 : ℤ) := by field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ β * T ^ 2 * a * (θ + T ^ (-8 : ℤ) / 2) + 7 * e := by gcongr
    _ ≤ _ := by linarith

private theorem infinity_chart_det (L : Type) [Field L] [NumberField L] :
    (InftyNodePairing.inftyNodeMatrix (L := L)).det = 1 := by
  simp [InftyNodePairing.inftyNodeMatrix, Matrix.det_fin_two]

private theorem infinity_chart_map {K : Type} [Field K] (f : 𝓞 L →+* K) :
    InftyNodePairing.inftyNodeMatrix.map f = projectiveChartMatrix (OnePoint.infty : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [InftyNodePairing.inftyNodeMatrix, projectiveChartMatrix]
private theorem infinity_chart_vector (K : Type) [Field K] :
    firstRowKernelVector (projectiveChartMatrix (OnePoint.infty : OnePoint K)) = (-1 : K) • ((1, 0) : K × K) := by
  simp [firstRowKernelVector, projectiveChartMatrix]

namespace ResidueSlopeData

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] {N : ℕ} [NeZero N]
  {coordinateModuli : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {C : Type} [Fintype C] [DecidableEq C] {p : LiftedFiltration L}
  (D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p)

/-- States that a filtration realizes the profile obtained by swapping the base and right weights at the distinguished automorphism. -/
def IsSwappedProfileRealization (D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p) (x : w.W.M.F) : Prop :=
  w.HasCenteredDigitBoxLift sc (D.shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.shearProfileData.τ) (some (.inr ()), D.shearProfileData.τ)) D.shearProfileData.V x

private theorem infinity_chart_off :
    D.cur.D.IsOffDivisor (firstRowKernelVector (toF (InftyNodePairing.inftyNodeMatrix (L := L)) : Matrix (Fin 2) (Fin 2) L)) := by
  rw [InftyNodePairing.toF_inftyNodeMatrix_eq, infinity_chart_vector]
  refine ⟨by simp, fun v ↦ ?_⟩
  simp [DivisorFiltrationData.windowLogLinearForm, D.cur.hg v, toF, upperUnipotentShearMatrix]

private theorem infinity_chart_eval :
    D.cur.D.divisorFiltration.evaluationFiber (firstRowKernelVector (toF (InftyNodePairing.inftyNodeMatrix (L := L)) : Matrix (Fin 2) (Fin 2) L)) =
      D.cur.D.divisorFiltration.evaluationFiber (1, 0) := by
  rw [InftyNodePairing.toF_inftyNodeMatrix_eq, infinity_chart_vector]
  exact fiber_smul_direction_eq _ _ $ by norm_num


/-- The order bound at infinity computed from the section scale, index, upper level, and source pairing estimate. -/
def infinityOrderBound (sourcePairingBound : ℝ) : ℝ := D.cur.k * D.shearProfileData.MatchesOrbitActivity * (g.β * sc.T ^ 2) * (sourcePairingBound + sc.T ^ (-8 : ℤ))

open Real in
/-- A bound on the reduced shear filtration's pairing with the source partition gives an upper bound on the order at infinity. -/
theorem infty_order_le_of_source_pairing (w₀ : C) (V₀ : DigitSampleSpace → 𝓞 L) (hOpenNeighborhood : Loc V₀)
    (hpr : uniformEventProb (fun o ↦ V₀ o ≠ D.shearProfileData.V none o + D.ul w₀ * D.shearProfileData.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc D.shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (D.shearProfileData.U γ)) x) (sourcePairingBound : ℝ) (hθ₀ : 0 ≤ sourcePairingBound)
    (hθ : conePairing (w.reduceFiltration p x) (D.residuePartitionFiltration D.shearProfileData.X) ≤ sourcePairingBound) (q : ℕ) (hq : 2 * scaleRankCutoff sc g ≤ q) :
    (w.res p).integratedReductionOrder D.cur.D.divisorFiltration OnePoint.infty q ≤ D.infinityOrderBound sourcePairingBound := by
  classical
  have hT := sc.hundred_le_scale
  have hA := D.activity_pos
  have hhi := ((one_le_pow₀ (by linarith)).trans D.scale_capacity_bound.1.2.2.2.1).trans (D.half_scale_le_lower_endpoint.trans D.lo_le)
  obtain ⟨y, hy, hd, hyc⟩ := D.cur.pairing_lower_at_finite_point _ (D.off D.c₀) (D.log_house_le _) D.hi hhi D.valuation_capacity_bound _
    (D.base_card.trans (exp_le_exp.mpr (by linarith))) _ D.base_uniform (liftModularBasisVector (w.binaryFormBasisPolynomial 1)) D.zero_lift ∅ (by simp) (by simp)
  have hcon := (w.res p).truncated_pairing_le_frob_add_order D.cur.D.divisorFiltration (by simp [upperUnipotentShearMatrix, Matrix.det_fin_two])
    (D.map_shear_eq_residue_matrix _ D.c₀ rfl) hy hq
  have hgap : D.shearProfileData.D₁ ≤ D.shearProfileData.divisorConstrainedLevel D.hi ∅ := by
    unfold SingleShearTransferDatum.divisorConstrainedLevel SingleShearTransferDatum.D₁ profileDiffIntegralSum
    rw [Finset.sum_empty, mul_zero, add_zero]
    refine le_add_of_nonneg_of_le (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioi fun _ hm ↦ div_nonneg (NNReal.coe_nonneg _) (le_of_lt hm)))
      (Finset.sum_le_sum fun m _ ↦ (setIntegral_congr_fun measurableSet_Ioi fun μ hm ↦ ?_).ge)
    by_cases h : (D.shearProfileData.b (none, D.shearProfileData.τ) m μ : ℝ) - D.shearProfileData.b (some (.inr D.shearProfileData.j), D.shearProfileData.τ) m μ = 0
    · simp [h]
    rw [min_eq_right (D.scaled_gap_support m μ h).2]
    exact mul_div_cancel_right₀ _ $ ne_of_gt hm
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.shearProfileData.MatchesOrbitActivity.toNNReal with ha
  have hac : (a : ℝ) = D.cur.k * D.shearProfileData.MatchesOrbitActivity := by rw [ha, NNReal.coe_mul, coe_toNNReal _ hA.le]; simp
  have ha0 := NNReal.coe_ne_zero.1 (by rw [hac]; exact (mul_pos D.index_pos hA).ne')
  set s := D.toRealCoordinates w₀
  have hF : ((w.res p).reducedFrobeniusDivisor D.cur.D.divisorFiltration).evaluationFiber s = a • D.normalizedLocalDivisor.evaluationFiber s := by
    rw [normalizedLocalDivisor, (w.res p).normalized_frobenius_divisor_eval, ← ha, smul_inv_smul₀ ha0, (w.res p).frobenius_divisor_eval_eq_reduced]
  set hh := (w.res p).reducedFrobeniusDivisor D.cur.D.divisorFiltration
  let Z := D.residuePartitionFiltration D.shearProfileData.X
  let V := D.normalizedLocalDivisor.evaluationFiber s
  let u := D.shearProfileData.MatchesOrbitActivity
  have hPn : radialNorm Z ≤ √sc.T := le_sqrt_of_sq_le (by
    unfold Z
    rw [norm_sq_partitionFiltration D.base_uniform.1, D.base_uniform.H, w.card_modular_basis_coordinates, Nat.cast_pow, log_pow]
    exact D.shearProfileData.base_modulus_N_bounds.2)
  have e1 := MetricCone.cone_pairing_sub_le_norm_mul_dist Z V $ w.reduceFiltration p x
  have e2 := mul_le_mul hPn (D.dist_residue_fiber_le_of_shear (D.ul w₀) (D.off w₀) (D.log_house_le w₀) w₀ rfl V₀ hOpenNeighborhood hpr x hx) dist_nonneg $ sqrt_nonneg _
  rw [cone_pairing_comm] at hθ
  have hw : conePairing Z V ≤ sourcePairingBound + √sc.T * (4 * sc.T ^ (-9 : ℤ)) := by
    unfold ResidueSlopeData.localProfileTolerance at e2
    linarith
  have e3 := MetricCone.cone_pairing_sub_le_norm_mul_dist (hh.evaluationFiber s) ((w.res p).reduceFiltration y) (D.hi.toNNReal • Z)
  rw [CompletedFamilyFiltration.norm_completed_filtration_eval, dist_comm] at e3
  have e4 := mul_le_mul_of_nonneg_left (show dist (D.hi.toNNReal • Z) ((w.res p).reduceFiltration y) ≤ 3 from
    dist_reduced_partition_le_three D.base_uniform.1 _ hd) (radial_norm_nonneg hh)
  have e5 : conePairing (hh.evaluationFiber s) (D.hi.toNNReal • Z) =
      D.hi * (D.cur.k * u * conePairing Z V) := by
    rw [cone_pairing_smul_right, hF, cone_pairing_smul_left, coe_toNNReal _ (zero_le_one.trans hhi), hac, cone_pairing_comm (D.normalizedLocalDivisor.evaluationFiber s)]
  have e6 := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ D.hi * (D.cur.k * u))
  have hb := (w.res p).frobenius_degree_add_orders_le D.cur.D.divisorFiltration {D.toRealCoordinates D.c₀, OnePoint.infty} q
  rw [Finset.sum_pair (show D.toRealCoordinates D.c₀ ≠ OnePoint.infty from OnePoint.coe_ne_infty _)] at hb
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hsl : CompletedFamilyFiltration.asymptoticJetPairing (D.toRealCoordinates D.c₀) ((w.res p).reduceFiltration y) hh - hh.degreeDefect ≤
      conePairing (hh.evaluationFiber s) ((w.res p).reduceFiltration y) :=
    ShuktaAnalysis.Field.FrobeniusPairingEstimates.slope_sub_defect_le_fiber_pairing (K := primeFieldAlgClosure p.1.P) (p.1.P : ℕ)
      _ s _ ((w.res p).frobenius_divisor_condition_degree D.cur.D.divisorFiltration).1
  have hfin := infty_order_error_sum_le hT g.base_scale_pos (a := D.cur.k * D.shearProfileData.MatchesOrbitActivity)
    (mul_le_mul D.scale_pow_sixty_le_index D.shearProfileData.beta_le_scale g.base_scale_pos.le (Nat.cast_nonneg _))
    D.valuation_capacity_bound hθ₀ D.cur.card_mul_inv_T_pow_five_le
  unfold ResidueSlopeData.infinityOrderBound
  linarith [mul_le_mul_of_nonneg_left hgap D.index_pos.le, D.cur.degree_le_of_approximation_transfer, D.cur.err_nonneg, D.triple_reduced_norm_le_error]

open OnePoint in
/-- The reduced infinity slope at a level below the lower endpoint bounds the base mass after subtracting the explicit order and profile errors. -/
theorem base_mass_infty_slope_bound {infinityOrderBound : ℝ}
    (hOr : ∀ q, 2 * scaleRankCutoff sc g ≤ q → (w.res p).integratedReductionOrder D.cur.D.divisorFiltration infty q ≤ infinityOrderBound)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseProfileMass - D.o - infinityOrderBound / (D.cur.k * D.shearProfileData.MatchesOrbitActivity) ≤ CompletedFamilyFiltration.asymptoticJetPairing infty (t • D.residuePartitionFiltration D.Y) D.normalizedLocalDivisor := by
  have hT := sc.hundred_le_scale
  have hA := D.activity_pos
  have := g.base_scale_pos
  have hK := mul_pos D.index_pos hA
  have hlo := ((one_le_pow₀ (by linarith)).trans D.scale_capacity_bound.1.2.2.2.1).trans D.half_scale_le_lower_endpoint
  have hY := D.shearProfileData.uniform_coord_U (.inr ())
  obtain ⟨y, hy, hd, hc⟩ := D.cur.pairing_lower_at_infty _ hlo (D.lo_le.trans D.valuation_capacity_bound) _
    (modular_card_le_exp_twice_of_log_bound (by linarith) (D.shearProfileData.coord_modulus_bounds (.inr ())).2) D.Y hY
    (liftModularBasisVector (w.binaryFormBasisPolynomial 1)) (event_prob_le_of_forall_false (fun o h ↦ h rfl) (by positivity)) ∅ (by simp) (by simp)
  rw [D.empty_profile_eq_scaled_base_mass] at hc
  have hN := (w.res p).normalized_frob_pairing_ge_trunc _ D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal (infinity_chart_det L)
    (infinity_chart_map p.1.ι) hy (dist_reduced_partition_le_three hY.1 _ hd) le_rfl (hOr _ le_rfl)
  rw [InftyNodePairing.toF_inftyNodeMatrix_eq, Real.coe_toNNReal _ hA.le] at hN
  have hM : D.lo * D.baseProfileMass - D.o - infinityOrderBound / (D.cur.k * D.shearProfileData.MatchesOrbitActivity) ≤
      CompletedFamilyFiltration.asymptoticJetPairing infty (D.lo.toNNReal • D.residuePartitionFiltration D.Y) D.normalizedLocalDivisor := by
    refine le_trans ?_ hN
    rw [sub_right_comm _ D.o]
    refine D.pairing_error ?_
    rw [mul_sub, mul_div_cancel₀ _ hK.ne']
    linarith [D.cur.err_nonneg, show 0 ≤ g.β ^ 2 * sc.T ^ 40 by positivity]
  let lo' := D.lo.toNNReal
  have hc' : (lo' : ℝ) = D.lo := Real.coe_toNNReal _ (by linarith)
  have hl : 0 < lo' := by rw [← NNReal.coe_pos, hc']; linarith
  let s := t / lo'
  have hs : s ≤ 1 := (div_le_one hl).2 (by rwa [← NNReal.coe_le_coe, hc'])
  have hst : s * lo' = t := div_mul_cancel₀ _ hl.ne'
  have hcc := CompletedFamilyFiltration.slope_pairing_has_pairing_properties D.normalizedLocalDivisor infty
    0 (lo' • D.residuePartitionFiltration D.Y) s ⟨s.2, by exact_mod_cast hs⟩
  rw [ConeCalculus.geodesic_interpolate_zero_left _ hs, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [CompletedFamilyFiltration.completed_filtration_pairing_zero, mul_zero, zero_add] at hcc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hM (NNReal.coe_nonneg s)).trans hcc)
  rw [mul_sub, mul_sub, ← mul_assoc, show (s : ℝ) * D.lo = t by rw [← hc', ← NNReal.coe_mul, hst]]
  have hE : 0 ≤ D.o + infinityOrderBound / (D.cur.k * D.shearProfileData.MatchesOrbitActivity) := add_nonneg (by unfold o; positivity)
    (div_nonneg (((w.res p).integrated_reduction_order_nonneg _ _ _).trans (hOr _ le_rfl)) hK.le)
  linarith [mul_le_of_le_one_left hE (by exact_mod_cast hs : (s : ℝ) ≤ 1)]

/-- Bounds the distance from the reduced swapped filtration to the infinity fiber by the section error and square root of the normalized order. -/
theorem swapped_filtration_dist_infty_le {infinityOrderBound : ℝ}
    (hOr : ∀ q, 2 * scaleRankCutoff sc g ≤ q → (w.res p).integratedReductionOrder D.cur.D.divisorFiltration OnePoint.infty q ≤ infinityOrderBound) (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc (D.shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.shearProfileData.τ) (some (.inr ()), D.shearProfileData.τ))
      D.shearProfileData.V x) :
    dist (D.normalizedLocalDivisor.evaluationFiber OnePoint.infty) (w.reduceFiltration p x) ≤ D.localProfileTolerance + √(2 * infinityOrderBound / D.cur.k) / D.shearProfileData.MatchesOrbitActivity := by
  have hA := D.activity_pos
  have := sc.hundred_le_scale
  let A := D.shearProfileData.MatchesOrbitActivity.toNNReal
  have hcoe := Real.coe_toNNReal _ hA.le
  let Z := w.res p
  let k : ℝ≥0 := D.cur.k
  let f := D.cur.D.divisorFiltration
  let U := Z.reduceFiltration (k⁻¹ • f.evaluationFiber (1, 0))
  let V := k⁻¹ • Z.reducedDivisorEval f (1, 0)
  have hs := Z.reduced_fiber_dist_sq_le_twice_order D.cur.D D.two_le_current_index
    (fun v ↦ (D.cur.hR v).le) (infinity_chart_det L) (infinity_chart_map p.1.ι)
    (infinity_chart_off D) (le_max_left _ (2 * scaleRankCutoff sc g))
  rw [infinity_chart_eval D, infinity_chart_vector, SubspaceReduction.reducedDivisorEval,
    fiber_smul_direction_eq _ _ (by norm_num : (-1 : primeFieldAlgClosure p.1.P) ≠ 0)] at hs
  have hd :=
    Real.le_sqrt_of_sq_le (hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hOr _ (le_max_right _ _)) (by norm_num)) (Nat.cast_nonneg _)))
  have he : D.normalizedLocalDivisor.evaluationFiber OnePoint.infty = A⁻¹ • V := by
    rw [normalizedLocalDivisor, SubspaceReduction.normalized_frobenius_divisor_eval]
    change (k * A)⁻¹ • Z.reducedDivisorEval f (1, 0) = _
    simp only [V, smul_smul, mul_inv, mul_comm]
  rw [he, ← inv_smul_smul₀ (NNReal.coe_pos.mp (hcoe ▸ hA)).ne' (w.reduceFiltration p x), dist_scale_cone_points, NNReal.coe_inv, hcoe,
    inv_mul_le_iff₀ hA, localProfileTolerance, zpow_neg, zpow_ofNat, mul_add, mul_div_cancel₀ _ hA.ne']
  refine ((dist_triangle V U _).trans (add_le_add ((dist_comm V U).le.trans hd) (D.fiber_error _ (by simp) x (D.cur.approx_at_infty x hx)).1)).trans ?_
  rw [div_eq_mul_inv (2 : ℝ)]
  linarith [show 0 ≤ D.shearProfileData.MatchesOrbitActivity * (sc.T ^ 9)⁻¹ by positivity]

/-- The slope at infinity bounds the scaled squared norm of the reduced swapped filtration up to the explicit error and normalized order. -/
theorem swapped_norm_sq_le_infty_slope {infinityOrderBound : ℝ}
    (hOr : ∀ q, 2 * scaleRankCutoff sc g ≤ q → (w.res p).integratedReductionOrder D.cur.D.divisorFiltration OnePoint.infty q ≤ infinityOrderBound) (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc (D.shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.shearProfileData.τ) (some (.inr ()), D.shearProfileData.τ))
      D.shearProfileData.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.shearProfileData.MatchesOrbitActivity) :
    t * radialNorm (w.reduceFiltration p x) ^ 2 - t * (radialNorm (w.reduceFiltration p x) + 1) * sc.T ^ (-8 : ℤ) - t * infinityOrderBound / (D.cur.k * D.shearProfileData.MatchesOrbitActivity ^ 2) ≤
      CompletedFamilyFiltration.asymptoticJetPairing OnePoint.infty (t • w.reduceFiltration p x) D.normalizedLocalDivisor := by
  have hA := D.activity_pos
  have ha := Real.coe_toNNReal _ hA.le
  obtain ⟨he, hr⟩ := D.fiber_error _ (by simp) x $ D.cur.approx_at_infty x hx
  rw [← infinity_chart_eval D] at he hr
  refine le_trans ?_ ((w.res p).slope_ge_of_reduced_fiber_approx D.cur.D D.two_le_current_index (fun v ↦ (D.cur.hR v).le) _ (infinity_chart_det L)
    (infinity_chart_map p.1.ι) (infinity_chart_off D) (le_max_left _ _) (hOr _ (le_max_right _ _)) he (show t ≤ _ by rwa [← NNReal.coe_le_coe, ha]))
  rw [(w.res p).frobenius_divisor_radial_norm_eq _ (infinity_chart_off D).1, ha]
  exact scaled_norm_sq_sub_errors_le t.2 hA D.index_pos (radial_norm_nonneg _) sc.hundred_le_scale hr


def IsReductionCompatible (D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : DigitSampleSpace → 𝓞 L, Loc V₀ ∧ uniformEventProb (fun o ↦ V₀ o ≠ D.shearProfileData.V none o + u * D.shearProfileData.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.HasCenteredDigitBoxLift sc D.shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (D.shearProfileData.U γ)) x

end ResidueSlopeData



open ValuedFiltration in
/-- Stores two residue slope datasets and the filtration, norm, and pairing estimates needed for a Frobenius shift. -/
structure FrobeniusShiftStep (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] (N : ℕ) [NeZero N]
    (coordinateModuli : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (C : Type) [Fintype C] [DecidableEq C] (p : LiftedFiltration L) where
  D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p
  E : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p
  X_eq : E.shearProfileData.X = D.shearProfileData.X
  right_samples_eq : E.Y = D.Y
  left_tuple_samples_eq : E.shearProfileData.T₀ = D.shearProfileData.T₀
  residue_representatives_eq : E.ul = D.ul
  zero_representatives_eq : E.c₀ = D.c₀
  base_profile_scale_eq_beta : D.shearProfileData.MatchesOrbitActivity = g.β
  comparisonBase : ℝ
  outer_scale_ge_hundred : 100 ≤ comparisonBase
  T_eq : sc.T = comparisonBase ^ 30
  B : DigitBlock
  hB : B.Is fun o ↦ (D.shearProfileData.X o, D.shearProfileData.T₀ o, D.Y o)
  sourceBlock : DigitBlock
  hBX : sourceBlock.Is D.shearProfileData.X
  targetBlock : DigitBlock
  target_block_represents_sample : targetBlock.Is D.Y
  xs : C → w.W.M.F
  base_sections_realize_shear : ∀ v, D.IsReductionCompatible (D.ul v) (xs v)
  us : C → w.W.M.F
  placed_sections_realize_shear : ∀ v, E.IsReductionCompatible (D.ul v) (us v)
  u' : w.W.M.F
  updated_section_realizes_swap : E.IsSwappedProfileRealization u'
  base_section_norm_eq_at_zero : ∀ v, radialNorm (w.reduceFiltration p (xs v)) = radialNorm (w.reduceFiltration p (xs D.c₀))
  placed_section_norm_eq_at_zero : ∀ v, radialNorm (w.reduceFiltration p (us v)) = radialNorm (w.reduceFiltration p (us D.c₀))
  cone_pairing_eq_joint_moment : ∀ v, conePairing (w.reduceFiltration p (xs v)) (w.reduceFiltration p (us v)) = conePairing (w.reduceFiltration p (xs D.c₀)) (w.reduceFiltration p (us D.c₀))
  norm_sq_base_section_le : radialNorm (w.reduceFiltration p (xs D.c₀)) ^ 2 ≤ comparisonBase ^ 6
  norm_sq_placed_section_le : radialNorm (w.reduceFiltration p (us D.c₀)) ^ 2 ≤ comparisonBase ^ 6
  norm_sq_updated_section_le : radialNorm (w.reduceFiltration p u') ^ 2 ≤ comparisonBase ^ 6
  realizationError : ℝ
  realization_error_nonneg : 0 ≤ realizationError
  realization_error_le_inv_pow_five : realizationError ≤ comparisonBase ^ (-145 : ℤ)
  abs_norm_sq_updated_sub_placed_le : |radialNorm (w.reduceFiltration p u') ^ 2 - radialNorm (w.reduceFiltration p (us D.c₀)) ^ 2| ≤ realizationError
  norm_sq_placed_le_target_mass_add : radialNorm (w.reduceFiltration p (us D.c₀)) ^ 2 ≤ E.baseAndLeftProfileMass + realizationError
  target_mass_le_norm_sq_placed_add : E.baseAndLeftProfileMass + E.distinguishedProfileMass ≤ radialNorm (w.reduceFiltration p (us D.c₀)) ^ 2 + realizationError
  inner_base_source_le : conePairing (w.reduceFiltration p (xs D.c₀)) (D.residuePartitionFiltration D.shearProfileData.X) ≤ D.baseProfileMass + realizationError
  inner_updated_target_le : conePairing (w.reduceFiltration p u') (D.residuePartitionFiltration D.Y) ≤ E.baseProfileMass + realizationError
  updated_source_dual_pairing_ge : -realizationError ≤ conePairing (w.reduceFiltration p u') (w.reduceFiltration p (sourceBlock.negateInput w.W))
  negY : -(D.distinguishedProfileMass + realizationError) ≤ conePairing (w.reduceFiltration p (xs D.c₀)) (w.reduceFiltration p (targetBlock.negateInput w.W))
  joint_block_reduced_dual_pair : IsOppositeFiltration (w.reduceFiltration p (B.top w.W)) (w.reduceFiltration p (B.negateInput w.W))
  source_block_reduced_dual_pair : IsOppositeFiltration (w.reduceFiltration p (sourceBlock.top w.W)) (w.reduceFiltration p (sourceBlock.negateInput w.W))
  target_block_reduced_dual_pair : IsOppositeFiltration (w.reduceFiltration p (targetBlock.top w.W)) (w.reduceFiltration p (targetBlock.negateInput w.W))
  updated_section_target_compatible : IsSplitAlongFiltration (w.reduceFiltration p (targetBlock.top w.W)) (w.reduceFiltration p (targetBlock.negateInput w.W)) (w.reduceFiltration p u')
  base_section_source_compatible : IsSplitAlongFiltration (w.reduceFiltration p (sourceBlock.top w.W)) (w.reduceFiltration p (sourceBlock.negateInput w.W)) (w.reduceFiltration p (xs D.c₀))
  target_single_mass_le : E.baseProfileMass ≤ comparisonBase
  norm_sq_source_sample_le : radialNorm (D.residuePartitionFiltration D.shearProfileData.X) ^ 2 ≤ comparisonBase
  norm_sq_target_sample_le : radialNorm (D.residuePartitionFiltration D.Y) ^ 2 ≤ comparisonBase
  target_infty_order_le : ∀ q, 2 * scaleRankCutoff sc g ≤ q →
    (w.res p).integratedReductionOrder E.cur.D.divisorFiltration OnePoint.infty q ≤ E.infinityOrderBound (6 * E.localProfileTolerance * √sc.T)

namespace FrobeniusShiftStep

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] {N : ℕ} [NeZero N]
  {coordinateModuli : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {C : Type} [Fintype C] [DecidableEq C] {p : LiftedFiltration L}
  (S : FrobeniusShiftStep w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.reduceFiltration p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.reduceFiltration p (S.us v)

/-- The squared radial norm of the reduced base section at the zero representative. -/
def baseSectionNormSq : ℝ := radialNorm (S.Φ S.D.c₀) ^ 2

/-- The squared radial norm of the reduced placed section at the zero representative. -/
def placedSectionNormSq : ℝ := radialNorm (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.comparisonBase ^ (-40 : ℤ)).toNNReal

/-- The explicit shift-step pairing error given by beta times the comparison base to power negative 140. -/
def shiftPairingError : ℝ := g.β * S.comparisonBase ^ (-140 : ℤ)

open CompletedFamilyFiltration in
/-- Collects the finiteness, norm, slope, and dual pairing bounds required of a section witnessing a shift comparison. -/
def IsShiftPairingWitness (ζ : CompletedFamilyFiltration (primeClosureFrobeniusAction p.1.P) (w.A.res p.1.P).M) (tripleWindowVariable HI : ℝ≥0) (baseAndLeftProfileMass distinguishedProfileMass : ℝ) : Prop :=
  ζ.HasFiniteFiltrationDegree ∧ radialNorm ζ ^ 2 ≤ S.baseSectionNormSq + S.comparisonBase ^ (-200 : ℤ) ∧
  (HI : ℝ) * distinguishedProfileMass - S.shiftPairingError ≤ asymptoticJetPairing OnePoint.infty (HI • S.E.residuePartitionFiltration S.E.Y) ζ - ζ.degreeDefect ∧
  (∀ v, (tripleWindowVariable : ℝ) * baseAndLeftProfileMass - S.shiftPairingError ≤ asymptoticJetPairing (S.E.toRealCoordinates v) (tripleWindowVariable • S.E.residuePartitionFiltration fun o ↦ (S.E.movedBoxCoordinate v o, S.E.shearProfileData.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * tripleWindowVariable : ℝ≥0) : ℝ) * S.baseSectionNormSq - S.shiftPairingError ≤ asymptoticJetPairing (S.E.toRealCoordinates v) ((S.δ * tripleWindowVariable) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (baseAndLeftProfileMass + distinguishedProfileMass) - S.shiftPairingError ≤ HI * conePairing ζ (constantLift (primeClosureFrobeniusAction p.1.P) (w.reduceFiltration p (S.B.negateInput w.W)))

end FrobeniusShiftStep


section

open CoordinateContraction

/-- Collects modulus, uniformity, norm, and window conditions for shifting one selected coordinate to a new position. -/
structure FrobeniusShiftHypotheses {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  realization_error_le_inv_pow_five : realizationError ≤ (sc.T ^ 5)⁻¹
  ok : K.AreFrobeniusProfilesAdmissible coordinateModuli a
  card : (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4
  unitIntervalMeasure : IsLocallyUniform (fun o γ ↦ X γ o)
  conditional_successor_mono : radialNorm (Λ.toRealCoordinates X) ^ 2 ≤ comparisonBase ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  half_scale_le_lower_endpoint : g.β ≤ lo
  lo_le : lo ≤ hi
  valuation_capacity_bound : hi ≤ g.β * comparisonBase ^ 2
  source_modulus_admissible : K.IsStrongFrobeniusModulus (coordinateModuli x)
  target_modulus_admissible : K.IsStrongFrobeniusModulus (coordinateModuli y)
  ratio : (coordinateModuli y : ℝ) * K.Γ ≤ coordinateModuli x
  positions_injective : Function.Injective pos
  selected_moduli_admissible : ∀ α, K.IsStrongFrobeniusModulus (coordinateModuli (pos α))
  selected_position_eq_source : pos α₀ = x
  target_outside_selected_range : y ∉ Set.range pos
  selected_profile_supported_in_window : ∀ m μ, (residueWindowProfile g (K.iA α₀) (inverseFrobeniusExponent p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

/-- The binary step profiles indexed by the context coordinates, using the scale grid and the residue parameter of the place. -/
abbrev contextBinaryProfiles {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α ↦ residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)

open Function in
structure FrobeniusComparisonData {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ} {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError}
    {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi') (sourceAutomorphism : L ≃ₐ[ℚ] L) where
  C : Type
  [residueIndexFintype : Fintype C]
  [residueIndexDecidableEq : DecidableEq C]
  residue_index_card_eq_prime_pow : Fintype.card C = liftedRationalPrime p ^ liftedResidueDegree p
  D : ResidueSlopeData w sc g c (RemainingCoordinates x y) (OtherModularCoordinates w coordinateModuli x y) (modularBasisCoordinates w.D (coordinateModuli y)) (coordinateModuli x) (contractedSideFactor coordinateModuli x y) C p
  hD : IsContractedProfile x y I.hxy X a sourceAutomorphism g.β D.shearProfileData
  E : ResidueSlopeData w sc g c (RemainingCoordinates x y) (OtherModularCoordinates w coordinateModuli x y) (modularBasisCoordinates w.D (coordinateModuli y)) (coordinateModuli x) (contractedSideFactor coordinateModuli x y) C p
  hE : IsContractedProfile x y I.hxy X (ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ (contextBinaryProfiles K)) σ lo E.shearProfileData
  zero_representatives_eq : E.c₀ = D.c₀
  residue_representatives_eq : E.ul = D.ul
  placedRealization : w.GradedSubspaceFamily sc ν coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ (contextBinaryProfiles K)) (sc.T ^ 5)⁻¹
  placed_realization_eq_context_section : ∀ X' : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun t α ↦ X' (pos α) t) →
    placedRealization.toRealCoordinates X' = K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 (pos α)) fun α ↦ X' (pos α)
  placed_part_eq_zero_off_range : ∀ γ, γ ∉ Set.range pos → placedRealization.part γ = 0
  updatedPlacedRealization : w.GradedSubspaceFamily sc ν coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles (update pos α₀ y) σ (contextBinaryProfiles K)) (sc.T ^ 5)⁻¹
  updated_realization_eq_context_section : ∀ X' : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun t α ↦ X' (update pos α₀ y α) t) →
    updatedPlacedRealization.toRealCoordinates X' = K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (update pos α₀ y α)) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 _)
      fun α ↦ X' (update pos α₀ y α)
  updated_part_eq_zero_off_range : ∀ γ, γ ∉ Set.range (update pos α₀ y) → updatedPlacedRealization.part γ = 0

attribute [instance] FrobeniusComparisonData.residueIndexFintype FrobeniusComparisonData.residueIndexDecidableEq

namespace FrobeniusComparisonConstruction

variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem shift_parameters_le_cube (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ inverseFrobeniusExponent p ∧ inverseFrobeniusExponent p ≤ comparisonBase ∧ 2 * inverseFrobeniusExponent p ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p := by
  have hB : (1 : ℝ) ≤ comparisonBase := by linarith [K.outer_scale_ge_hundred]
  have hTc := K.scale_capacity_bound.1.2.2.2.1
  have hb := (one_le_pow₀ (by rw [K.T_eq]; exact one_le_pow₀ hB)).trans hTc
  have hP2 : (2 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ liftedRationalPrime p := by linarith
  obtain ⟨-, hf1, hfd⟩ := residue_norm_prime_pow_and_degree p
  have hQ : 1 ≤ inverseFrobeniusExponent p := one_le_pow₀ hP1
  refine ⟨hTc.trans ((le_mul_of_one_le_right (by linarith) hB).trans ((le_self_pow₀ (one_le_mul_of_one_le_of_one_le hb hB) (by norm_num)).trans K.cube_scale_le_rounding_parameter)), hQ,
    (pow_le_pow_right₀ hP1 (Nat.sub_le _ _)).trans ((pow_le_pow_right₀ hP1 (by rw [ShuktaAnalyticData.card_basis_index_eq_finrank]; exact hfd)).trans K.prime_pow_basis_card_le_scale), ?_⟩
  have : (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p = inverseFrobeniusExponent p * liftedRationalPrime p := by
    have hf : 1 ≤ liftedResidueDegree p := hf1
    unfold inverseFrobeniusExponent; rw [← pow_succ, Nat.sub_add_cancel hf]
  rw [this]; nlinarith

open Function in
private theorem update_injective_of_fresh_value {κ ν : Type} [DecidableEq κ] {pos : κ → ν}
    (hpos : Injective pos) (α₀ : κ) {y : ν} (hy : y ∉ Set.range pos) :
    Injective (update pos α₀ y) := by
  intro a b h
  have := fun i ↦ show pos i ≠ y from fun e ↦ hy ⟨i, e⟩
  grind [Function.update, Function.Injective]

open ShuktaAnalyticData in
/-- Constructs source and target comparison data with the prescribed windows and representatives when the source automorphism is Frobenius or the identity. -/
theorem exists_comparison_data_of_source_aut (hH : HasStepDigitPatternLifts L) :
    ∃ c0 : ℕ, 1000 ≤ c0 ∧ ∀ c : ℕ, c0 ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ {w : ShuktaAnalyticData L} {sc g comparisonBase σ p κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ)
      {ν} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a realizationError Λ X x y lo hi pos a0 lo' hi'}
      (I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos a0 lo' hi') (sourceAutomorphism : L ≃ₐ[ℚ] L), (sourceAutomorphism = σ ∨ sourceAutomorphism = 1) → IsProfileDropAtAutomorphism (g := g) a x y sourceAutomorphism lo hi →
      hi ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2 → ∀ targetLowerLevel : ℝ, g.β ≤ targetLowerLevel → targetLowerLevel ≤ lo' → lo ≤ lo' →
      hi' ≤ targetLowerLevel * inverseFrobeniusExponent p → hi' ≤ hi * inverseFrobeniusExponent p →
    ∃ EncodedInteraction : FrobeniusComparisonData I sourceAutomorphism, EncodedInteraction.D.lo = lo ∧ EncodedInteraction.D.hi = hi ∧ EncodedInteraction.E.lo = targetLowerLevel ∧ EncodedInteraction.E.hi = hi' := by
  obtain ⟨c₂, hc2, hR⟩ := exists_residue_slope_data hH
  refine ⟨c₂, hc2, ?_⟩
  intro c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X x y lo hi pos a0 lo' hi' I sourceAutomorphism hTauLeGap hSourceStepWindowData hD targetLowerLevel
    hBetaLeTargetLowerScale hTargetLowerLevelLeWindowStart hlo hRealTermsNonneg hComplexTermsNonneg
  classical
  have hSecondaryRatePos : 2 ≤ c := by omega
  obtain ⟨hG, hQHeightPos, hLevelGadgetBounds, hTwiceResidueParameterLeCard⟩ := shift_parameters_le_cube K
  have hBaseScaleGeOne : (1 : ℝ) ≤ comparisonBase := by linarith [K.outer_scale_ge_hundred]
  have hCorrespondenceTransfer : comparisonBase ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hBaseScaleGeOne (by norm_num)
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hb := g.base_scale_pos
  have hPositiveMultiplicity := hb.trans_le I.half_scale_le_lower_endpoint
  have hTargetLowerScalePos := hb.trans_le hBetaLeTargetLowerScale
  have hLogHiLeT := I.valuation_capacity_bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hCorrespondenceTransfer 2) hb.le)
  have hTargetUpperLeScaledBeta : hi' ≤ g.β * sc.T ^ 2 := (hComplexTermsNonneg.trans (mul_le_mul I.valuation_capacity_bound hLevelGadgetBounds (by linarith) (mul_nonneg hb.le (sq_nonneg _)))).trans
    (by rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_left (by rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ hBaseScaleGeOne (by norm_num)) hb.le)
  have h12 : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [K.outer_scale_ge_hundred])
  have hResidueCardPowNonneg : (0 : ℝ) ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p := by positivity
  obtain ⟨C, _, _, c0, ul, hZeroRepresentative, hcard, -, hProdIndexCardLeT, hinj, hneg, hHouseEstimate⟩ := BoundedResidueRepresentatives.exists_bounded_residue_representatives K
  have hRepCardEqResiduePrimePow : Fintype.card C = liftedRationalPrime p ^ liftedResidueDegree p := by
    rw [← hcard, ← show Ideal.absNorm (RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]]
    exact (residue_norm_prime_pow_and_degree p).1
  have ht : ∀ τ : L ≃ₐ[ℚ] L, τ = σ ∨ τ = 1 → Function.Injective (fun v ↦ p.1.ι (τ • ul v)) ∧ ∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L) := by
    rintro τ (rfl | rfl)
    · exact ⟨hinj, hneg⟩
    refine ⟨fun v v' h ↦ hinj ?_, fun v n hn h ↦ hneg v n hn ?_⟩ <;> simp only [one_smul] at h
    · show p.1.ι (σ • ul v) = p.1.ι (σ • ul v')
      rw [K.frob, K.frob, h]
    · rw [h]
      have := map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) n
      rwa [MulSemiringAction.toRingHom_apply] at this
  have hRepresentativeCardFormula : (Fintype.card C : ℝ) = (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p := by exact_mod_cast hRepCardEqResiduePrimePow
  have hRightModulusPowGap : (coordinateModuli y : ℝ) * sc.T ^ c ≤ coordinateModuli x :=
    le_trans (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) I.ratio
  obtain ⟨shearProfileData, hFiberWitnessBounds⟩ := exists_contracted_profile K (c := c) hcF hSecondaryRatePos I.ok (by linarith [I.card]) I.unitIntervalMeasure I.hxy hRightModulusPowGap sourceAutomorphism
    le_rfl (le_mul_of_one_le_right hb.le (one_le_pow₀ hSummationOrLowerBound)) (interlacing_of_step_window hSourceStepWindowData) (weight_gap_bounds_of_step_window hSourceStepWindowData hSummationOrLowerBound I.half_scale_le_lower_endpoint le_rfl (Or.inr rfl)) (weights_eq_off_aut_of_step_window hSourceStepWindowData)
  have hSourceWindowRatioLeCard : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hPositiveMultiplicity, hRepresentativeCardFormula]
    nlinarith [mul_nonneg hResidueCardPowNonneg hPositiveMultiplicity.le]
  have hContractedAutEqFrobOrIdentity : shearProfileData.τ = σ ∨ shearProfileData.τ = 1 := by rw [hFiberWitnessBounds.1]; exact hTauLeGap
  obtain ⟨D, hSourceProfileEq, -, hSourceLowerEndpointEq, hSourceUpperEndpointEq, hSourceZeroIndexEq, hSourceRepresentativesEq⟩ := hR c hc w sc g K.scale_capacity_bound _ _ _ _ _ shearProfileData ∅ (by simp) p lo hi I.half_scale_le_lower_endpoint I.lo_le hLogHiLeT (contracted_truncation_of_step_window hFiberWitnessBounds hSourceStepWindowData) C hSourceWindowRatioLeCard c0 ul hZeroRepresentative
    hcard hProdIndexCardLeT (ht _ hContractedAutEqFrobOrIdentity).1 (ht _ hContractedAutEqFrobOrIdentity).2 hHouseEstimate
  have hx : ∀ m μ, extendSingleAutomorphismProfiles pos σ (contextBinaryProfiles K) (x, σ) m μ = residueWindowProfile g (K.iA a0) (inverseFrobeniusExponent p) m μ := by
    simp [extendSingleAutomorphismProfiles, ← I.selected_position_eq_source, I.positions_injective.extend_apply, contextBinaryProfiles]
  have hy : ∀ τ m μ, extendSingleAutomorphismProfiles pos σ (contextBinaryProfiles K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp [extendSingleAutomorphismProfiles, Function.extend_apply' _ _ _ I.target_outside_selected_range]
  obtain ⟨targetContractedProfile, hSE⟩ := exists_contracted_profile K hcF hSecondaryRatePos
    (FrobeniusComparisonData.ComparisonPlacedProfiles.admissible_injectively_placed_profiles K coordinateModuli I.ok.2 pos I.positions_injective) (by linarith [I.card])
    I.unitIntervalMeasure I.hxy hRightModulusPowGap σ I.half_scale_le_lower_endpoint (I.lo_le.trans hLogHiLeT)
    (fun m μ ↦ by
      simp only [hy, hx]
      rw [show residueWindowProfile g (K.iA a0) (inverseFrobeniusExponent p) (m + 1) μ = 0 by simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile]]
      exact ⟨bot_le, le_rfl⟩)
    (fun m μ h ↦ by
      simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
      rcases FrobeniusNormBounds.binary_box_profile_eq_zero_or_one g (K.iA a0) (inverseFrobeniusExponent p) m μ with h0 | h1
      · exact absurd (by rw [h0]; rfl) h
      · rw [h1, NNReal.coe_one, mul_one]
        exact ⟨by linarith [I.half_scale_le_lower_endpoint, div_le_self hb.le (one_le_pow₀ hSummationOrLowerBound : (1 : ℝ) ≤ sc.T ^ 2)], hlo.trans (I.selected_profile_supported_in_window m μ h).1⟩)
    fun t' h ↦ by simp only [extendSingleAutomorphismProfiles, if_neg h]
  have hTargetAdjustedTruncationWindow : targetContractedProfile.HasCompatibleProfile targetLowerLevel hi' := fun m μ h ↦ by
    obtain ⟨ht, -, -, -, -, -, -, ha⟩ := hSE
    rw [ha, ha] at h
    have e1 : sourceOfTag x y I.hxy none = x := rfl
    have e2 : sourceOfTag x y I.hxy (some (.inr targetContractedProfile.j)) = y := rfl
    rw [e1, e2, ht, hy, hx, NNReal.coe_zero, sub_zero] at h
    exact (I.selected_profile_supported_in_window m μ h).imp_left hTargetLowerLevelLeWindowStart.trans
  have hTargetWindowEndpointsOrdered : lo' ≤ hi' := by
    by_contra! h
    have hz (μ) : (residueWindowProfile g (K.iA a0) (inverseFrobeniusExponent p) 0 μ : ℝ) = 0 := by
      by_contra e
      obtain ⟨u, v⟩ := I.selected_profile_supported_in_window 0 μ e
      linarith
    have hq : (2 : ℝ) ≤ inverseFrobeniusExponent p := by
      have := ResidueDegreeFacts.one_le_residue_degree p
      have hne : liftedResidueDegree p ≠ 1 := fun h ↦ I.hσ ((residue_degree_eq_one_iff_frob_eq_one p K.frob).1 h)
      have h2 : (2 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast p.1.P.2.two_le
      exact h2.trans (le_self_pow₀ (by linarith) (by omega))
    have hm := (residue_window_profile_bounds g (K.iA a0) hQHeightPos).1
    simp [logTotalValuation, hz] at hm
    linarith [Real.log_le_log (by norm_num) hq, Real.log_two_gt_d9, g.log_step_le_one_fiftieth]
  have hTargetWindowRatioLeCard : hi' / targetLowerLevel ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hTargetLowerScalePos, hRepresentativeCardFormula]
    nlinarith [mul_nonneg hResidueCardPowNonneg hTargetLowerScalePos.le]
  have hTauFormula : targetContractedProfile.τ = σ ∨ targetContractedProfile.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, hTargetProfileEq, -, hTargetLowerEndpointEq, hTargetUpperEndpointEq, hTargetZeroIndexEq, hTargetRepresentativesEq⟩ := hR c hc w sc g K.scale_capacity_bound _ _ _ _ _ targetContractedProfile ∅ (by simp) p targetLowerLevel hi' hBetaLeTargetLowerScale (le_trans hTargetLowerLevelLeWindowStart hTargetWindowEndpointsOrdered) hTargetUpperLeScaledBeta hTargetAdjustedTruncationWindow C
    hTargetWindowRatioLeCard c0 ul hZeroRepresentative hcard hProdIndexCardLeT (ht _ hTauFormula).1 (ht _ hTauFormula).2 hHouseEstimate
  obtain ⟨placedRealization, hPointwiseRewrite, hz⟩ := K.good ν coordinateModuli pos I.positions_injective $ K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 (pos α)
  obtain ⟨updatedPlacedRealization, hPlacedRealizationFormula, hz'⟩ := K.good ν coordinateModuli (Function.update pos a0 y) (update_injective_of_fresh_value I.positions_injective a0 I.target_outside_selected_range) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 _)
  exact ⟨⟨C, hRepCardEqResiduePrimePow, D, hSourceProfileEq.symm ▸ hFiberWitnessBounds, E, hTargetProfileEq.symm ▸ hSE,
    hTargetZeroIndexEq.trans hSourceZeroIndexEq.symm, hTargetRepresentativesEq.trans hSourceRepresentativesEq.symm,
    placedRealization, hPointwiseRewrite, hz, updatedPlacedRealization, hPlacedRealizationFormula, hz'⟩,
    hSourceLowerEndpointEq, hSourceUpperEndpointEq, hTargetLowerEndpointEq, hTargetUpperEndpointEq⟩

end FrobeniusComparisonConstruction

/-- Constructs comparison data for a shift whose source and target use the same Frobenius automorphism. -/
theorem exists_same_aut_comparison_data (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi'),
      IsProfileDropAtAutomorphism (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * inverseFrobeniusExponent p →
      hi * inverseFrobeniusExponent p ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2 →
    ∃ EncodedInteraction : FrobeniusComparisonData I σ, EncodedInteraction.D.lo = lo ∧ EncodedInteraction.D.hi = hi ∧ EncodedInteraction.E.lo = Real.exp g.η * hi ∧ EncodedInteraction.E.hi = hi' := by
  obtain ⟨c₀, hc0, H⟩ := FrobeniusComparisonConstruction.exists_comparison_data_of_source_aut hH
  refine ⟨c₀, hc0, fun c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X x y lo hi pos α₀ lo' hi' I hW h1 h2 h3 ↦ ?_⟩
  have hq := (FrobeniusComparisonConstruction.shift_parameters_le_cube K).2.1
  have hb := I.half_scale_le_lower_endpoint.trans I.lo_le
  have h0 := g.base_scale_pos.trans_le hb
  have he := Real.one_le_exp g.log_step_pos.le
  have hE : Real.exp g.η * hi ≤ lo' := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos g.η).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  exact H c hc cF hcF K I σ (Or.inl rfl) hW
    (by nlinarith) (Real.exp g.η * hi) (by nlinarith) hE (by nlinarith [I.lo_le]) (by nlinarith [mul_pos h0 (one_pos.trans_le hq)]) h2

/-- Constructs comparison data for a shift from the identity automorphism to the designated Frobenius automorphism. -/
theorem exists_identity_to_frob_comparison_data (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi'),
      IsProfileDropAtAutomorphism (g := g) a x y 1 lo hi → lo ≤ lo' → inverseFrobeniusExponent p * hi ≤ (liftedRationalPrime p : ℝ) ^ liftedResidueDegree p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * inverseFrobeniusExponent p →
    ∃ EncodedInteraction : FrobeniusComparisonData I 1, EncodedInteraction.D.lo = lo ∧ EncodedInteraction.D.hi = hi ∧ EncodedInteraction.E.lo = lo' ∧ EncodedInteraction.E.hi = hi' := by
  obtain ⟨c₀, hc0, H⟩ := FrobeniusComparisonConstruction.exists_comparison_data_of_source_aut hH
  refine ⟨c₀, hc0, fun c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X x y lo hi pos α₀ lo' hi' I hW h1 h2 h3 ↦ ?_⟩
  have hq := (FrobeniusComparisonConstruction.shift_parameters_le_cube K).2.1
  have hq0 : 0 ≤ inverseFrobeniusExponent p := by linarith
  have h0 := g.base_scale_pos.trans_le I.half_scale_le_lower_endpoint
  have h4 : hi' ≤ lo * inverseFrobeniusExponent p :=
    h3.trans (by nlinarith [Real.exp_le_one_iff.2 (by linarith [g.log_step_pos] : -g.η ≤ 0), mul_pos h0 (one_pos.trans_le hq)])
  exact H c hc cF hcF K I 1 (Or.inr rfl) hW
    (by nlinarith [I.lo_le]) lo' (I.half_scale_le_lower_endpoint.trans h1) le_rfl h1 (h4.trans (by gcongr)) (h4.trans (by gcongr; exact I.lo_le))

namespace FrobeniusComparisonData

variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ} {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError}
  {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : FrobeniusShiftHypotheses K coordinateModuli a realizationError Λ X x y lo hi pos α₀ lo' hi'} {sourceAutomorphism : L ≃ₐ[ℚ] L} (EncodedInteraction : FrobeniusComparisonData I sourceAutomorphism)

/-- The original weight realization after shearing the first selected sample by the indicated residue representative. -/
def baseShearSection (v : EncodedInteraction.C) : w.W.M.F := Λ.toRealCoordinates (Function.update X x (EncodedInteraction.D.movedBoxCoordinate v))

/-- The placed weight realization after shearing the first selected sample by the indicated residue representative. -/
def placedShearSection (v : EncodedInteraction.C) : w.W.M.F := EncodedInteraction.placedRealization.toRealCoordinates (Function.update X x (EncodedInteraction.D.movedBoxCoordinate v))

def u' : w.W.M.F := EncodedInteraction.updatedPlacedRealization.toRealCoordinates X


/-- A sample-space action realizes the simultaneous family update obtained by shearing the selected source coordinate. -/
theorem exists_action_eq_shear_update (v : EncodedInteraction.C) : ∃ g : DigitRenamingGroup, ∀ γ, renameDigits g (X γ) = Function.update X x (EncodedInteraction.D.movedBoxCoordinate v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := EncodedInteraction.hD
  obtain ⟨hS, -, hind⟩ := locally_uniform_pair_iff.1 (ResiduePreservingResampling.uniform_coordinate_partition x I.unitIntervalMeasure)
  obtain ⟨g, hg1, hg2⟩ := exists_rename_by_dependent_equiv hS hind fun z ↦ Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli x)
    (EncodedInteraction.D.ul v * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (z ⟨y, I.hxy.symm⟩)))
  refine ⟨g, fun γ ↦ ?_⟩
  rcases eq_or_ne γ x with rfl | hv
  · rw [Function.update_self, hg1]
    (simp only [ResidueSlopeData.movedBoxCoordinate, ResidueSlopeData.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hv]
    funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hv⟩

theorem contraction_capacity_error_le (v : EncodedInteraction.C) : IsLocallyUniform (EncodedInteraction.D.movedBoxCoordinate v) := by
  obtain ⟨g, hg⟩ := EncodedInteraction.exists_action_eq_shear_update v
  have h := IsLocallyUniform.renameDigits ((locally_uniform_pi_iff.1 I.unitIntervalMeasure).1 x) g
  rwa [hg, Function.update_self] at h


/-- The two sheared realizations are obtained from their original realizations by a single common sample-space action. -/
theorem exists_common_action_on_shear_sections (v : EncodedInteraction.C) : ∃ g : DigitRenamingGroup, EncodedInteraction.baseShearSection v = g • Λ.toRealCoordinates X ∧ EncodedInteraction.placedShearSection v = g • EncodedInteraction.placedRealization.toRealCoordinates X := by
  obtain ⟨g, hg⟩ := EncodedInteraction.exists_action_eq_shear_update v
  exact ⟨g, (ShearEquivariance.smul_weight_realization_eq Λ X _ ((locally_uniform_pi_iff.1 I.unitIntervalMeasure).1) g hg).symm,
    (ShearEquivariance.smul_weight_realization_eq EncodedInteraction.placedRealization X _ ((locally_uniform_pi_iff.1 I.unitIntervalMeasure).1) g hg).symm⟩

theorem representative_shear_eq_source_at_zero : EncodedInteraction.D.movedBoxCoordinate EncodedInteraction.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := EncodedInteraction.hD
  funext o
  simp [ResidueSlopeData.movedBoxCoordinate, EncodedInteraction.D.zero_representative_eq, hXD, translateModularCoords, reduce_basis_coords_zero]

theorem placed_shear_section_at_zero : EncodedInteraction.placedShearSection EncodedInteraction.D.c₀ = EncodedInteraction.placedRealization.toRealCoordinates X := by
  unfold FrobeniusComparisonData.placedShearSection
  rw [representative_shear_eq_source_at_zero, Function.update_eq_self]

/-- The probability of wrapping when lifting a representative shear is at most a quarter of the tolerance. -/
theorem comparison_shear_wrap_prob_le (v : EncodedInteraction.C) :
    uniformEventProb (fun o ↦ w.liftBasisVariable 1 (EncodedInteraction.D.movedBoxCoordinate v) o ≠ w.liftBasisVariable 1 (X x) o + EncodedInteraction.D.ul v * w.liftBasisVariable 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, hDU, -, -⟩ := EncodedInteraction.hD
  rw [← hDX, ← hDU]
  let sp := EncodedInteraction.D.shearProfileData
  let T := sc.T
  let b := g.β
  have hR := EncodedInteraction.D.scale_capacity_bound
  have hT : 1 ≤ T := by linarith [sc.hundred_le_scale]
  have hD : (Fintype.card w.D : ℝ) ≤ T := by
    nlinarith [sp.card, (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card (Option (RemainingCoordinates x y ⊕ Unit))), (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]
  have hF : w.fieldConstant ^ 2 ≤ T := (pow_le_pow_right₀ (by linarith [w.uniform_field_degree_estimates.hundred]) (by norm_num)).trans hR.2.2.2
  have h := sp.unitIntervalMeasure
  have hi : Indep sp.X fun o ↦ EncodedInteraction.D.ul v * w.liftBasisVariable 1 (sp.U (.inr ())) o :=
    DigitProbability.indep_of_right_factor h.indep_generated_of_disjoint_supports fun o o' h' ↦ by
      simp only [ShuktaAnalyticData.liftBasisVariable, sp.inr_factors_through_T1 () o o' (congrArg Prod.snd h')]
  refine (ResiduePreservingResampling.prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial 1) h.joint_uniform_fst hi
    fun o ↦ ModularShearBounds.abs_repr_mul_lift_le_basis_house w _ (EncodedInteraction.D.pi_house_le_bound v) (sp.U (.inr ()) o)).trans ?_
  have hb := (pow_le_pow_right₀ hT EncodedInteraction.D.interpolation_exponent_ge_thousand).trans hR.1.2.2.2.1
  have hb1 := (one_le_pow₀ hT).trans hb
  have h4 : 4 * T ^ 65 ≤ b ^ 2 := by
    have : 4 * T ^ 65 ≤ T ^ 935 * T ^ 65 := by gcongr; linarith [le_self_pow₀ hT (show 935 ≠ 0 by norm_num), sc.hundred_le_scale]
    nlinarith
  have hG : b ^ 3 ≤ K.Γ := le_trans (by gcongr; nlinarith [K.outer_scale_ge_hundred]) K.cube_scale_le_rounding_parameter
  have ht : 0 ≤ sc.τ / 4 := by linarith [sc.mismatch_tolerance_pos]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))]
  calc (Fintype.card w.D : ℝ) * (w.fieldConstant ^ 2 * Fintype.card w.D * T ^ 62 * coordinateModuli y) ≤ T * (T * T * T ^ 62 * coordinateModuli y) := by gcongr
    _ ≤ coordinateModuli y * b ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (coordinateModuli y))]
    _ = b⁻¹ / 4 * (coordinateModuli y * b ^ 3) := by field_simp
    _ ≤ sc.τ / 4 * (coordinateModuli y * K.Γ) := mul_le_mul (div_le_div_of_nonneg_right hR.1.1.2 (by norm_num)) (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) (by positivity) ht
    _ ≤ sc.τ / 4 * coordinateModuli x := mul_le_mul_of_nonneg_left I.ratio ht

open Real in
theorem binary_profile_mass_le_window_ratio (g : IsScaledIntegral) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    logTotalValuation n (residueWindowProfile g iA Q) ≤ Q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [logTotalValuation] using (zero_le_one.trans hQ : 0 ≤ Q)
  unfold logTotalValuation
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · by_cases h : iA + 1 ≤ residueWindowEnd g iA Q
    · let a := scaledGridLevel g (iA + 1)
      let b := scaledGridLevel g (residueWindowEnd g iA Q)
      have ha : 0 < a := mul_pos g.base_scale_pos (exp_pos _)
      have hab : a ≤ b := gridLevel_mono g h
      have hf (μ : ℝ) : (residueWindowProfile g iA Q 0 μ : ℝ) / μ =
          (Set.Ioc a b).indicator (fun t ↦ t⁻¹) μ := by
        rw [residueWindowProfile, TiledWindowSupport.step_profile_zero_eq_indicator_Ioc g h]
        change (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) μ / μ = _
        by_cases hm' : μ ∈ Set.Ioc a b <;> simp [hm', one_div]
      have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ hm' ↦ ha.trans hm'.1
      simp only [hf]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
      have heta := g.log_step_pos
      have hfloor := (le_div_iff₀ heta).mp $ Nat.floor_le (div_nonneg (log_nonneg hQ) heta.le)
      have hindex : (residueWindowEnd g iA Q : ℝ) ≤ iA + (⌊log Q / g.η⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_le (iA + ⌊log Q / g.η⌋₊) 1
      unfold a b scaledGridLevel
      rw [mul_div_mul_left _ _ g.base_scale_pos.ne', ← exp_sub, log_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hindex heta.le, log_le_sub_one_of_pos (zero_lt_one.trans_le hQ)]
    · simpa [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, Finset.Ico_eq_empty_of_le (le_of_not_ge h)] using (zero_le_one.trans hQ : 0 ≤ Q)
  · intro m _ hm
    simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, hm]

theorem context_binary_profile_mass_le_base (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α : κ) :
    logTotalValuation sc.n (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) ≤ comparisonBase := by
  obtain ⟨-, hQHeightPos, hLevelGadgetBounds, -⟩ := FrobeniusComparisonConstruction.shift_parameters_le_cube K
  exact (binary_profile_mass_le_window_ratio g (K.iA α) sc.n hQHeightPos).trans hLevelGadgetBounds

private theorem inv_scale_pow_five_le_base_zpow {T : ℝ} (hT : T = comparisonBase ^ 30) (hSummationOrLowerBound : 1 ≤ comparisonBase) : (T ^ 5)⁻¹ ≤ comparisonBase ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = comparisonBase ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ hSummationOrLowerBound $ by norm_num

private theorem reduced_block_opposite (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (B : DigitBlock) :
    ValuedFiltration.IsOppositeFiltration (w.reduceFiltration p (B.top w.W))
      (w.reduceFiltration p (B.negateInput w.W)) := by
  simpa only [one_smul] using reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p B 1

open ValuedFiltration in
private theorem reduce_realization_block (p : LiftedFiltration L) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
    (hU : ∀ γ, IsLocallyUniform (X γ)) (z : ν) {B : DigitBlock} (hB : B.Is (X z))
    (hoff : B.IsLocalOffBlock (fun t (γ : {γ // γ ≠ z}) ↦ X γ.1 t)) :
    IsSplitAlongFiltration (w.reduceFiltration p (B.top w.W))
      (w.reduceFiltration p (B.negateInput w.W)) (w.reduceFiltration p (Λ.toRealCoordinates X)) ∧
    conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (w.reduceFiltration p (B.negateInput w.W)) =
      conePairing (Λ.part z (X z)) (B.negateInput w.W) := by
  classical
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have h := (block_top_and_opposite w.toNumberFieldLocalShuktaData B).symm
  have hS : ∀ γ, IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → conePairing (B.negateInput w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hv : γ = z
    · subst hv
      exact ⟨block_compatible_of_finite_support w.toNumberFieldLocalShuktaData B (FiniteDigitModels.block_support_of_input_fixed hB (Λ.fix _ _ (hU _))), fun h ↦ absurd rfl h⟩
    · have hk := embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B (Λ.replication_bound _ _ (hU _))
        (((Λ.fix _ _ (hU _)).mono fun o o' h ↦ congrFun h ⟨γ, hv⟩ : DigitFiltrations.IsFixedOverVariable (fun o (v' : {γ // γ ≠ z}) ↦ X v'.1 o) (Λ.part γ (X γ))).complCoordPartition hoff)
      exact ⟨hk.1, fun _ ↦ hk.2.2⟩
  have hip := relation_finset_box_fold
    (r := fun z a ↦ IsSplitAlongFiltration (B.negateInput w.W) (B.top w.W) z ∧ conePairing (B.negateInput w.W) z = a)
    ⟨(FiniteDigitModels.opposite_compatible_set_is_cone h).zero, by simp⟩
    (fun _ _ _ _ hx hy ↦ ⟨h.is_split_along_box hx.1 hy.1, by rw [h.pairing_box_eq_add_of_flat_locus hx.1 hy.1, hx.2, hy.2]⟩)
    (s := Finset.univ) (u := fun γ ↦ Λ.part γ (X γ)) (c := fun γ ↦ conePairing (B.negateInput w.W) (Λ.part γ (X γ)))
    fun γ _ ↦ ⟨(hS γ).1.symm, rfl⟩
  have htop : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.top w.W) := by
    rw [hB.top]; exact finite_support_image_of_local_expansion hB.localExpansion
  obtain ⟨hr, he, -⟩ := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p
    (finite_support_image_negate_input B) htop h h hip.1 (reduced_block_opposite w p B).symm
  refine ⟨hr.symm, he.trans ?_⟩
  rw [cone_pairing_comm _ (B.negateInput w.W), hip.2, Fintype.sum_eq_single z fun γ hv ↦ (hS γ).2 hv, cone_pairing_comm]

private theorem modular_partition_norm_sq {K : Type} [Field K]
    (W : FilteredSubspaceSystem K) {q : ℕ} [NeZero q]
    {Z : DigitSampleSpace → modularBasisCoordinates w.D q} (hZ : IsLocallyUniform Z) :
    radialNorm (kernelPartitionFiltration W Z) ^ 2 = Fintype.card w.D * Real.log q := by
  rw [norm_sq_partitionFiltration hZ.1, hZ.H, w.card_modular_basis_coordinates, Nat.cast_pow, Real.log_pow]

private theorem block_norm_sq_le
    (hT : sc.T = comparisonBase ^ 30) (hb : 1 ≤ comparisonBase) {q : ℕ} [NeZero q]
    {Z : DigitSampleSpace → modularBasisCoordinates w.D q} (hZ : IsLocallyUniform Z) {B : DigitBlock}
    (hB : B.Is Z) (h : (Fintype.card w.D : ℝ) * Real.log q ≤ comparisonBase) : radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  rw [hB.top, modular_partition_norm_sq _ hZ, hT, ← pow_mul]
  exact h.trans (le_self_pow₀ hb (by norm_num))

private theorem exists_coordinate_block_off_complement (hX : IsLocallyUniform (fun o γ ↦ X γ o)) (z : ν) :
    ∃ B : DigitBlock, B.Is (X z) ∧ B.IsLocalOffBlock (fun o (γ : {γ // γ ≠ z}) ↦ X γ.1 o) := by
  obtain ⟨hu, -, hi⟩ := locally_uniform_pair_iff.1 (ResiduePreservingResampling.uniform_coordinate_partition z hX)
  exact hu.exists_lift_of_slice_tuple_mem_up hi
private theorem realization_pairing_le (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) (hX : IsLocallyUniform fun t γ ↦ X γ t)
    (z : ν) (hT : sc.T = comparisonBase ^ 30) (hb : 100 ≤ comparisonBase)
    (hz : (Fintype.card w.D : ℝ) * Real.log (coordinateModuli z) ≤ comparisonBase) (ho : realizationError ≤ (sc.T ^ 5)⁻¹) :
    conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (kernelPartitionFiltration (w.A.res p.1.P) (X z)) ≤
      ShuktaAnalyticData.galoisProfileMass sc a z + comparisonBase ^ (-145 : ℤ) := by
  obtain ⟨B, hB, hoff⟩ := exists_coordinate_block_off_complement hX z
  have hU := (locally_uniform_pi_iff.1 hX).1
  obtain ⟨hs, hp⟩ := reduce_realization_block p Λ hU z hB hoff
  rw [← rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p (hU z).1,
    ← hB.top, (reduced_block_opposite w p B).symm.pairing_opposite_eq_neg hs.symm, hp]
  have h1 : (1 : ℝ) ≤ comparisonBase := by linarith
  linarith [Λ.neg_le z (X z) (hU z) B (block_norm_sq_le hT h1 (hU z) hB hz), inv_scale_pow_five_le_base_zpow hT h1]

open ShuktaAnalyticData in
theorem placed_mass_eq_extended_profile_mass (sc : DigitApproximationScales) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (componentProfiles : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : galoisProfileMass sc (extendSingleAutomorphismProfiles pos σ componentProfiles) γ = logTotalValuation sc.n (Function.extend pos componentProfiles 0 γ) := by
  rw [galoisProfileMass, Fintype.sum_eq_single σ fun τ h ↦ by simp [extendSingleAutomorphismProfiles, h, logTotalValuation]]
  simp [extendSingleAutomorphismProfiles]

open Finset in
theorem sum_total_mass_place_eq (sc : DigitApproximationScales) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (componentProfiles : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, ShuktaAnalyticData.galoisProfileMass sc (ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ componentProfiles) γ = ∑ α, logTotalValuation sc.n (componentProfiles α) := by
  simp only [placed_mass_eq_extended_profile_mass]
  have hz : ∀ γ ∈ (univ : Finset ν), γ ∉ univ.image pos →
      logTotalValuation sc.n (Function.extend pos componentProfiles 0 γ) = 0 := fun γ _ hv ↦ by
    rw [Function.extend_apply' _ _ _ (by simpa using hv)]
    simp [logTotalValuation]
  rw [← sum_subset (subset_univ _) hz, sum_image fun a _ b _ h ↦ hpos h]
  simp [hpos.extend_apply]

theorem small (hBaseScaleGeHundred : 100 ≤ comparisonBase) :
    0 ≤ comparisonBase ^ (-146 : ℤ) ∧ 2 * comparisonBase ^ (-146 : ℤ) ≤ comparisonBase ^ (-145 : ℤ) ∧ comparisonBase ^ (-146 : ℤ) ≤ 1 ∧ comparisonBase ^ 2 + 1 ≤ comparisonBase ^ 6 := by
  have h0 : 0 < comparisonBase := by linarith
  refine ⟨by positivity, ?_, zpow_le_one_of_nonpos₀ (by linarith) (by decide), ?_⟩
  · calc
      _ ≤ comparisonBase * comparisonBase ^ (-146 : ℤ) := by gcongr; linarith
      _ = _ := by rw [← zpow_one_add₀ h0.ne']; norm_num
  · nlinarith [show 2 ≤ comparisonBase ^ 4 by linarith [le_self_pow₀ (by linarith : 1 ≤ comparisonBase) (by decide : 4 ≠ 0)], show 1 ≤ comparisonBase ^ 2 by nlinarith,
      show comparisonBase ^ 6 = comparisonBase ^ 2 * comparisonBase ^ 4 by ring]
open Finset in
theorem sum_profile_mass_le_sq : ∑ α, logTotalValuation sc.n (contextBinaryProfiles K α) ≤ comparisonBase ^ 2 := by
  refine (sum_le_sum fun α _ ↦ context_binary_profile_mass_le_base K α).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right K.card $ by linarith [K.outer_scale_ge_hundred]

theorem abs_norm_sq_sub_sum_mass_le {pos' : κ → ν} (Λ' : w.GradedSubspaceFamily sc ν coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles pos' σ (contextBinaryProfiles K)) (sc.T ^ 5)⁻¹)
    (hDerivedCaseBound : Function.Injective pos') (hX : IsLocallyUniform fun t γ ↦ X γ t) (hc : (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4) :
    |radialNorm (Λ'.toRealCoordinates X) ^ 2 - ∑ α, logTotalValuation sc.n (contextBinaryProfiles K α)| ≤ comparisonBase ^ (-146 : ℤ) := by
  have h := Λ'.realization_norm_sq_error_of_binary σ (fun γ t' h ↦ by simp [ShuktaAnalyticData.extendSingleAutomorphismProfiles, h])
    (fun γ m μ ↦ by
      unfold ShuktaAnalyticData.extendSingleAutomorphismProfiles
      split_ifs
      · by_cases h : ∃ α, pos' α = γ
        · obtain ⟨α, rfl⟩ := h
          rw [hDerivedCaseBound.extend_apply]
          exact FrobeniusNormBounds.binary_box_profile_eq_zero_or_one g (K.iA α) _ m μ
        · rw [Function.extend_apply' _ _ _ h]
          left
          rfl
      · left
        rfl) hX
  rw [sum_total_mass_place_eq sc hDerivedCaseBound] at h
  have h0 : (0 : ℝ) < comparisonBase := by linarith [K.outer_scale_ge_hundred]
  rw [show comparisonBase ^ (-146 : ℤ) = comparisonBase ^ 4 * (sc.T ^ 5)⁻¹ by
    rw [K.T_eq, zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]; field_simp]
  exact h.trans (mul_le_mul_of_nonneg_right hc (by rw [K.T_eq]; positivity))

theorem target_mass_identities : EncodedInteraction.E.baseAndLeftProfileMass + EncodedInteraction.E.distinguishedProfileMass = ∑ α, logTotalValuation sc.n (contextBinaryProfiles K α) ∧ EncodedInteraction.E.distinguishedProfileMass = 0 ∧
    EncodedInteraction.E.baseProfileMass = logTotalValuation sc.n (contextBinaryProfiles K α₀) := by
  have hx := contracted_base_mass_eq_source_mass EncodedInteraction.hE
  have hy := contracted_right_mass_eq_target_mass EncodedInteraction.hE
  let f := ShuktaAnalyticData.galoisProfileMass sc $ ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ (contextBinaryProfiles K)
  have h1 := Finset.add_sum_erase _ f $ Finset.mem_univ x
  have h2 := Finset.add_sum_erase _ f $ Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [ResidueSlopeData.baseAndLeftProfileMass, ResidueSlopeData.baseProfileMass, ResidueSlopeData.distinguishedProfileMass]
    rw [hx, other_profile_mass_eq_sum_erase_pair EncodedInteraction.hE, hy, ← sum_total_mass_place_eq sc I.positions_injective σ (contextBinaryProfiles K)]
    linarith
  · simp only [ResidueSlopeData.distinguishedProfileMass]
    rw [hy, placed_mass_eq_extended_profile_mass, Function.extend_apply' _ _ _ fun h ↦ I.target_outside_selected_range h]
    simp [logTotalValuation]
  · simp only [ResidueSlopeData.baseProfileMass]
    rw [hx, placed_mass_eq_extended_profile_mass, ← I.selected_position_eq_source, I.positions_injective.extend_apply]

theorem base_shear_realizes_source_profile (v : EncodedInteraction.C) : EncodedInteraction.D.IsReductionCompatible (EncodedInteraction.D.ul v) (EncodedInteraction.baseShearSection v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := EncodedInteraction.hD
  have hu := EncodedInteraction.contraction_capacity_error_le v
  refine ⟨w.liftBasisVariable 1 (EncodedInteraction.D.movedBoxCoordinate v), hu.1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1)), ?_,
    realizes_contracted_profile_of_update K I.ok I.unitIntervalMeasure EncodedInteraction.hD Λ _ hu⟩
  have h := EncodedInteraction.comparison_shear_wrap_prob_le v
  rw [← hXD, ← hUy] at h
  exact h

theorem placed_shear_realizes_target_profile (v : EncodedInteraction.C) : EncodedInteraction.E.IsReductionCompatible (EncodedInteraction.D.ul v) (EncodedInteraction.placedShearSection v) := by
  obtain ⟨-, -, hXE, -, -, hTargetRightSampleEq, -, -⟩ := EncodedInteraction.hE
  have hu := EncodedInteraction.contraction_capacity_error_le v
  refine ⟨w.liftBasisVariable 1 (EncodedInteraction.D.movedBoxCoordinate v), hu.1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1)), ?_,
    realizes_contracted_profile_of_update K (ComparisonPlacedProfiles.admissible_injectively_placed_profiles K coordinateModuli I.ok.2 pos I.positions_injective) I.unitIntervalMeasure EncodedInteraction.hE EncodedInteraction.placedRealization _ hu⟩
  have h := EncodedInteraction.comparison_shear_wrap_prob_le v
  rw [← hXE, ← hTargetRightSampleEq] at h
  exact h

theorem updated_section_realizes_swapped_profile : EncodedInteraction.E.IsSwappedProfileRealization EncodedInteraction.u' := by
  classical
  obtain ⟨ht, -⟩ := EncodedInteraction.hE
  have h := realizes_contracted_profile_of_swap K (ComparisonPlacedProfiles.admissible_injectively_placed_profiles K coordinateModuli I.ok.2 pos I.positions_injective) I.unitIntervalMeasure EncodedInteraction.hE
    (by convert PlacedProfileSwap.placed_profile_update_eq_comp_swap pos I.positions_injective α₀ x y I.selected_position_eq_source I.target_outside_selected_range σ (contextBinaryProfiles K)) EncodedInteraction.updatedPlacedRealization
  unfold ResidueSlopeData.IsSwappedProfileRealization
  rw [ht]
  convert h
  rfl

theorem base_section_zero_eq_realization : EncodedInteraction.baseShearSection EncodedInteraction.D.c₀ = Λ.toRealCoordinates X := by
  rw [baseShearSection, representative_shear_eq_source_at_zero, Function.update_eq_self]

theorem base_section_norm_eq_at_zero (v : EncodedInteraction.C) : radialNorm (w.reduceFiltration p (EncodedInteraction.baseShearSection v)) = radialNorm (w.reduceFiltration p (EncodedInteraction.baseShearSection EncodedInteraction.D.c₀)) := by
  obtain ⟨γ, h, -⟩ := EncodedInteraction.exists_common_action_on_shear_sections v
  rw [h, EncodedInteraction.base_section_zero_eq_realization, (w.reduceFiltration_mean_eq p _).2, (w.reduceFiltration_mean_eq p _).2]
  exact NontrivialShearComparison.radial_norm_smul _ _ _

theorem placed_section_norm_eq_at_zero (v : EncodedInteraction.C) : radialNorm (w.reduceFiltration p (EncodedInteraction.placedShearSection v)) = radialNorm (w.reduceFiltration p (EncodedInteraction.placedShearSection EncodedInteraction.D.c₀)) := by
  obtain ⟨γ, -, h⟩ := EncodedInteraction.exists_common_action_on_shear_sections v
  rw [h, EncodedInteraction.placed_shear_section_at_zero, (w.reduceFiltration_mean_eq p _).2, (w.reduceFiltration_mean_eq p _).2]
  exact NontrivialShearComparison.radial_norm_smul _ _ _

theorem cone_pairing_eq_joint_moment (v : EncodedInteraction.C) :
    conePairing (w.reduceFiltration p (EncodedInteraction.baseShearSection v)) (w.reduceFiltration p (EncodedInteraction.placedShearSection v)) = conePairing (w.reduceFiltration p (EncodedInteraction.baseShearSection EncodedInteraction.D.c₀)) (w.reduceFiltration p (EncodedInteraction.placedShearSection EncodedInteraction.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := EncodedInteraction.exists_common_action_on_shear_sections v
  have hr : ∀ z : w.W.M.F, w.reduceFiltration p (g • z) = g • w.reduceFiltration p z := fun z ↦ NumberFieldLocalShuktaData.reduceFiltration_dist_eq _ _ g z
  rw [hx, hu, EncodedInteraction.base_section_zero_eq_realization, EncodedInteraction.placed_shear_section_at_zero, hr, hr, pairing_smul_eq]

theorem placed_section_zero_eq_context : EncodedInteraction.placedShearSection EncodedInteraction.D.c₀ =
    K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 (pos α)) fun α ↦ X (pos α) := by
  rw [EncodedInteraction.placed_shear_section_at_zero]
  exact EncodedInteraction.placed_realization_eq_context_section X $ PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli pos I.positions_injective X I.unitIntervalMeasure

theorem updated_section_eq_context_update : EncodedInteraction.u' = K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (Function.update pos α₀ y α)) (K.projective_family_moduli_of_admissible fun α ↦ I.ok.2 _)
    fun α ↦ X (Function.update pos α₀ y α) :=
  EncodedInteraction.updated_realization_eq_context_section X (PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli _ (FrobeniusComparisonConstruction.update_injective_of_fresh_value I.positions_injective α₀ I.target_outside_selected_range) X I.unitIntervalMeasure)

theorem exists_comparison_blocks_with_pairings : ∃ B sourceBlock targetBlock : DigitBlock, (B.Is fun o ↦ (EncodedInteraction.D.shearProfileData.X o, EncodedInteraction.D.shearProfileData.T₀ o, EncodedInteraction.D.Y o)) ∧ sourceBlock.Is EncodedInteraction.D.shearProfileData.X ∧
    targetBlock.Is EncodedInteraction.D.Y ∧
    -comparisonBase ^ (-145 : ℤ) ≤ conePairing (w.reduceFiltration p EncodedInteraction.u') (w.reduceFiltration p (sourceBlock.negateInput w.W)) ∧
    -(EncodedInteraction.D.distinguishedProfileMass + comparisonBase ^ (-145 : ℤ)) ≤ conePairing (w.reduceFiltration p (EncodedInteraction.baseShearSection EncodedInteraction.D.c₀)) (w.reduceFiltration p (targetBlock.negateInput w.W)) ∧
    ValuedFiltration.IsOppositeFiltration (w.reduceFiltration p (B.top w.W)) (w.reduceFiltration p (B.negateInput w.W)) ∧
    ValuedFiltration.IsOppositeFiltration (w.reduceFiltration p (sourceBlock.top w.W)) (w.reduceFiltration p (sourceBlock.negateInput w.W)) ∧
    ValuedFiltration.IsOppositeFiltration (w.reduceFiltration p (targetBlock.top w.W)) (w.reduceFiltration p (targetBlock.negateInput w.W)) ∧
    ValuedFiltration.IsSplitAlongFiltration (w.reduceFiltration p (targetBlock.top w.W)) (w.reduceFiltration p (targetBlock.negateInput w.W)) (w.reduceFiltration p EncodedInteraction.u') ∧
    ValuedFiltration.IsSplitAlongFiltration (w.reduceFiltration p (sourceBlock.top w.W)) (w.reduceFiltration p (sourceBlock.negateInput w.W)) (w.reduceFiltration p (EncodedInteraction.baseShearSection EncodedInteraction.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, -, ht1, hUy, -⟩ := EncodedInteraction.hD
  have hY : EncodedInteraction.D.Y = X y := hUy
  have hU := (locally_uniform_pi_iff.1 I.unitIntervalMeasure).1
  have hSummationOrLowerBound : (1 : ℝ) ≤ comparisonBase := by linarith [K.outer_scale_ge_hundred]
  obtain ⟨B, hB⟩ := EncodedInteraction.D.shearProfileData.unitIntervalMeasure.exists_block_of_uniform
  obtain ⟨sourceBlock, hBX, hSelectedBlockAwayFromComplement⟩ := exists_coordinate_block_off_complement I.unitIntervalMeasure x
  obtain ⟨targetBlock, target_block_represents_sample, hOtherSamplesOffTargetBlock⟩ := exists_coordinate_block_off_complement I.unitIntervalMeasure y
  have hBt : B.Is fun o ↦ (EncodedInteraction.D.shearProfileData.X o, EncodedInteraction.D.shearProfileData.T₀ o, EncodedInteraction.D.Y o) := by
    rw [show EncodedInteraction.D.Y = EncodedInteraction.D.shearProfileData.T₁ from hY.trans ht1.symm]
    exact hB
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, ha⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at ha; exact I.hxy ha.symm
    · rw [Function.update_of_ne h] at ha
      exact h $ I.positions_injective (ha.trans I.selected_position_eq_source.symm)
  have hop := reduced_block_opposite w p
  have hx0 : EncodedInteraction.updatedPlacedRealization.part x (X x) = 0 := by rw [EncodedInteraction.updated_part_eq_zero_off_range x hxr]; rfl
  refine ⟨B, sourceBlock, targetBlock, hBt, hX ▸ hBX, hY ▸ target_block_represents_sample,
    ?_, ?_, hop B, hop sourceBlock, hop targetBlock, (reduce_realization_block p EncodedInteraction.updatedPlacedRealization hU y target_block_represents_sample hOtherSamplesOffTargetBlock).1, ?_⟩
  · rw [u', (reduce_realization_block p EncodedInteraction.updatedPlacedRealization hU x hBX hSelectedBlockAwayFromComplement).2, hx0, cone_pairing_zero_left]
    exact neg_nonpos.2 (zpow_nonneg (by linarith) _)
  · rw [EncodedInteraction.base_section_zero_eq_realization, (reduce_realization_block p Λ hU y target_block_represents_sample hOtherSamplesOffTargetBlock).2, ResidueSlopeData.distinguishedProfileMass, contracted_right_mass_eq_target_mass EncodedInteraction.hD]
    linarith [Λ.neg_le y (X y) (hU y) targetBlock (block_norm_sq_le K.T_eq hSummationOrLowerBound (hU y) target_block_represents_sample I.target_modulus_admissible.2.2.2),
      I.realization_error_le_inv_pow_five.trans (inv_scale_pow_five_le_base_zpow K.T_eq hSummationOrLowerBound)]
  · rw [EncodedInteraction.base_section_zero_eq_realization]
    exact (reduce_realization_block p Λ hU x hBX hSelectedBlockAwayFromComplement).1

theorem norm_sq_base_section_le : radialNorm (w.reduceFiltration p (EncodedInteraction.baseShearSection EncodedInteraction.D.c₀)) ^ 2 ≤ comparisonBase ^ 6 := by
  rw [(w.reduceFiltration_mean_eq p _).2, EncodedInteraction.base_section_zero_eq_realization]
  exact I.conditional_successor_mono

theorem norm_sq_placed_section_le : radialNorm (w.reduceFiltration p (EncodedInteraction.placedShearSection EncodedInteraction.D.c₀)) ^ 2 ≤ comparisonBase ^ 6 := by
  rw [(w.reduceFiltration_mean_eq p _).2, EncodedInteraction.placed_shear_section_at_zero]
  linarith [abs_le.1 (abs_norm_sq_sub_sum_mass_le EncodedInteraction.placedRealization I.positions_injective I.unitIntervalMeasure I.card), sum_profile_mass_le_sq (K := K), small K.outer_scale_ge_hundred]

theorem norm_sq_updated_section_le : radialNorm (w.reduceFiltration p EncodedInteraction.u') ^ 2 ≤ comparisonBase ^ 6 := by
  rw [(w.reduceFiltration_mean_eq p _).2, u']
  linarith [abs_le.1 (abs_norm_sq_sub_sum_mass_le EncodedInteraction.updatedPlacedRealization
    (FrobeniusComparisonConstruction.update_injective_of_fresh_value I.positions_injective α₀ I.target_outside_selected_range) I.unitIntervalMeasure I.card), sum_profile_mass_le_sq (K := K), small K.outer_scale_ge_hundred]

theorem abs_norm_sq_updated_sub_placed_le :
    |radialNorm (w.reduceFiltration p EncodedInteraction.u') ^ 2 - radialNorm (w.reduceFiltration p (EncodedInteraction.placedShearSection EncodedInteraction.D.c₀)) ^ 2| ≤ comparisonBase ^ (-145 : ℤ) := by
  rw [(w.reduceFiltration_mean_eq p _).2, (w.reduceFiltration_mean_eq p _).2, EncodedInteraction.placed_shear_section_at_zero, u', abs_le]
  constructor <;> linarith [abs_le.1 (abs_norm_sq_sub_sum_mass_le EncodedInteraction.updatedPlacedRealization
    (FrobeniusComparisonConstruction.update_injective_of_fresh_value I.positions_injective α₀ I.target_outside_selected_range) I.unitIntervalMeasure I.card),
    abs_le.1 (abs_norm_sq_sub_sum_mass_le EncodedInteraction.placedRealization I.positions_injective I.unitIntervalMeasure I.card), small K.outer_scale_ge_hundred]

theorem norm_sq_placed_le_target_mass_add : radialNorm (w.reduceFiltration p (EncodedInteraction.placedShearSection EncodedInteraction.D.c₀)) ^ 2 ≤ EncodedInteraction.E.baseAndLeftProfileMass + comparisonBase ^ (-145 : ℤ) := by
  rw [(w.reduceFiltration_mean_eq p _).2, EncodedInteraction.placed_shear_section_at_zero]
  linarith [abs_le.1 (abs_norm_sq_sub_sum_mass_le EncodedInteraction.placedRealization I.positions_injective I.unitIntervalMeasure I.card), EncodedInteraction.target_mass_identities, small K.outer_scale_ge_hundred]

theorem target_mass_le_norm_sq_placed_add : EncodedInteraction.E.baseAndLeftProfileMass + EncodedInteraction.E.distinguishedProfileMass ≤ radialNorm (w.reduceFiltration p (EncodedInteraction.placedShearSection EncodedInteraction.D.c₀)) ^ 2 + comparisonBase ^ (-145 : ℤ) := by
  rw [(w.reduceFiltration_mean_eq p _).2, EncodedInteraction.placed_shear_section_at_zero]
  linarith [abs_le.1 (abs_norm_sq_sub_sum_mass_le EncodedInteraction.placedRealization I.positions_injective I.unitIntervalMeasure I.card), EncodedInteraction.target_mass_identities, small K.outer_scale_ge_hundred]

theorem inner_base_source_le : conePairing (w.reduceFiltration p (EncodedInteraction.baseShearSection EncodedInteraction.D.c₀)) (EncodedInteraction.D.residuePartitionFiltration EncodedInteraction.D.shearProfileData.X) ≤ EncodedInteraction.D.baseProfileMass + comparisonBase ^ (-145 : ℤ) := by
  unfold ResidueSlopeData.residuePartitionFiltration ResidueSlopeData.baseProfileMass
  rw [EncodedInteraction.base_section_zero_eq_realization, EncodedInteraction.hD.2.2.1, contracted_base_mass_eq_source_mass EncodedInteraction.hD]
  exact realization_pairing_le Λ I.unitIntervalMeasure x K.T_eq K.outer_scale_ge_hundred I.source_modulus_admissible.2.2.2 I.realization_error_le_inv_pow_five

theorem inner_updated_target_le : conePairing (w.reduceFiltration p EncodedInteraction.u') (EncodedInteraction.D.residuePartitionFiltration EncodedInteraction.D.Y) ≤ EncodedInteraction.E.baseProfileMass + comparisonBase ^ (-145 : ℤ) := by
  unfold ResidueSlopeData.residuePartitionFiltration ResidueSlopeData.Y u'
  rw [EncodedInteraction.hD.2.2.2.2.2.1, EncodedInteraction.target_mass_identities.2.2]
  have he := (FrobeniusComparisonConstruction.update_injective_of_fresh_value I.positions_injective α₀ I.target_outside_selected_range).extend_apply (contextBinaryProfiles K) 0 α₀
  rw [Function.update_self] at he
  have h := realization_pairing_le (p := p) EncodedInteraction.updatedPlacedRealization I.unitIntervalMeasure y K.T_eq K.outer_scale_ge_hundred I.target_modulus_admissible.2.2.2 le_rfl
  rw [placed_mass_eq_extended_profile_mass, he] at h
  exact h

theorem target_single_mass_le : EncodedInteraction.E.baseProfileMass ≤ comparisonBase := by
  rw [EncodedInteraction.target_mass_identities.2.2]
  exact context_binary_profile_mass_le_base K α₀

theorem norm_sq_source_sample_le : radialNorm (EncodedInteraction.D.residuePartitionFiltration EncodedInteraction.D.shearProfileData.X) ^ 2 ≤ comparisonBase := by
  unfold ResidueSlopeData.residuePartitionFiltration
  rw [EncodedInteraction.hD.2.2.1, modular_partition_norm_sq _ ((locally_uniform_pi_iff.1 I.unitIntervalMeasure).1 x)]
  exact I.source_modulus_admissible.2.2.2

theorem norm_sq_target_sample_le : radialNorm (EncodedInteraction.D.residuePartitionFiltration EncodedInteraction.D.Y) ^ 2 ≤ comparisonBase := by
  unfold ResidueSlopeData.residuePartitionFiltration ResidueSlopeData.Y
  rw [EncodedInteraction.hD.2.2.2.2.2.1]
  change radialNorm (kernelPartitionFiltration (w.A.res p.1.P) (X y)) ^ 2 ≤ _
  rw [modular_partition_norm_sq _ ((locally_uniform_pi_iff.1 I.unitIntervalMeasure).1 y)]
  exact I.target_modulus_admissible.2.2.2

end FrobeniusComparisonData

end


open ResiduePreservingResampling DigitProbabilityLemmas

/-- A coordinate with an independent residue admits an independent uniform replacement preserving that residue and staying within the reduced filtration distance bound. -/
theorem exists_indep_lift_with_same_residue (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α), IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) →
    ∀ {Δ : Type} (W : DigitSampleSpace → Δ), Loc W →
      Indep (reduceModularSample p (fixedEntryIndex α₀)) (fun o ↦ (W o, fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o)) →
    ∃ L₀ : DigitSampleSpace → modularBasisCoordinates w.D (N α₀), IsLocallyUniform L₀ ∧ reduceModularSample p L₀ = reduceModularSample p (fixedEntryIndex α₀) ∧
      Indep L₀ (fun o ↦ (W o, fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o)) ∧
      dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (Function.update fixedEntryIndex α₀ L₀))) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, H⟩ := dist_reduced_frame_le_of_residue_zero hH
  refine ⟨cm + 1, fun c hc cF w sc g comparisonBase σ p κ _ _ K a N _ hN hS F hU Δ W hW hE ↦ ?_⟩
  have mv := H c (by omega) cF w sc g comparisonBase σ p κ K a
  obtain ⟨M, ρ, hsN, hsM, hsr, hG1, hNq, hMq, hMN, hMA, hrA, hNqA, hNqG, hrG, hErr, hWrap, hls, hGB⟩ :=
    exists_resampling_moduli_with_bounds K (by omega) (hS a) (by linarith [sc.seven_le_upperY])
  haveI := NeZero.mk hMA.1
  haveI := NeZero.mk hrA.1
  haveI := NeZero.mk hNqA.1
  haveI := NeZero.of_pos hMq
  haveI := updated_modulus_ne_zero N a M
  have hS0 := fun α ↦ K.modulus_admissible_of_strong (hS α)
  have hS1 : ∀ α, K.IsFrobeniusModulus (Function.update N a M α) := fun α ↦ by
    by_cases h : α = a <;> simp [h, hMA, hS0]
  have hA1 := K.projective_family_moduli_of_admissible hS1
  obtain ⟨hFa, hOu, hFE⟩ := locally_uniform_pair_iff.1 (uniform_coordinate_partition a hU)
  obtain ⟨R1, hR, hRI⟩ := exists_uniform_indep_of_local (modularBasisCoordinates w.D (M / K.Γ ^ 2)) (uniform_coordinate_partition a hU).1
  let basis := w.binaryFormBasisPolynomial 1
  have hFaR := (hRI.mono (determined_by_refl _) (determined_by_pair_left _ _)).symm
  let mix := randomizedRadixResidue (D := w.D) (K.Γ ^ 2) (N := N a) (N₁ := M)
  set X1 := fun ω ↦ mix (F a ω) (R1 ω)
  obtain ⟨hXQ, hXQE⟩ := randomized_radix_split_uniform_indep hsN hsM hFa hR hFaR
    ((hRI.box_assoc_on_compatible_points hFE).1.mono (fun _ _ ↦ congrArg Prod.swap) (determined_by_refl _))
  set T1 := updateModularSample F a X1
  have e1 : w.liftBasisVariable 1 (T1 a) = w.liftBasisVariable 1 X1 := lift_updated_sample_at_index _ F a X1
  obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hp0 : p.1.ι (σ • ((K.Γ ^ 2 : ℕ) : 𝓞 L)) = 0 := by
    rw [K.frob, hk]
    simp only [liftedRationalPrime]
    rw [← pow_mul, Nat.cast_pow, map_pow, RingHom.mem_ker.1 (prime_mem_residue_hom_ker p.1.ι)]
    simp [hk0, p.1.P.2.ne_zero]
  have mvA := mv _ _ hA1 hN hS1 hS0 $ fun _ h ↦ by simp [h]
  have dA := mvA T1 F (fun α h ↦ (update_modular_sample_of_ne_heq F a X1 h).symm) _ _ hNqA
    (by simpa using hNqG) (uniform_update_and_aux_of_external F a (locally_uniform_pair_iff.2 ⟨hXQ, hOu, hXQE⟩)) hU _ hp0 hls (by rw [e1]; exact (radix_split_lift_error_prob_le basis hsN hsM hFa hR hFaR).trans hErr)
  obtain ⟨π, hpk, hpH, hpD⟩ := exists_term_repeat_subspace w.toNumberFieldLocalShuktaData w.uniform_field_degree_estimates.short w.uniform_field_degree_estimates.clearing_integer_pos w.uniform_field_degree_estimates.clearing_integer_le_constant p
    (by simpa [liftedRationalPrime] using K.prime_gt_field_complexity)
  have hsp : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact hpD (k * 2) (by omega)
  obtain ⟨kp, hkp, hkpI⟩ := exists_uniform_indep_of_local (modularBasisCoordinates w.D ρ × modularBasisCoordinates w.D (N a / K.Γ ^ 2)) (hW.commonRefinement (hU.1.commonRefinement hR.1))
  set R := fun ω ↦ (kp ω).1
  set Z' := fun ω ↦ (kp ω).2
  have hJ : IsLocallyUniform (commonRefinement R Z') := hkp
  obtain ⟨hRu, hZu, hRZ⟩ := locally_uniform_pair_iff.1 hJ
  have hRV :=
    hkpI.mono (fun _ _ ↦ congrArg Prod.fst) (determined_by_refl _)
  have hHigh :=
    ((show Indep _ (commonRefinement R Z') from hkpI.symm).box_assoc_on_compatible_points hRZ).1
  set X2 := fun ω ↦ translateModularCoords basis (X1 ω) (π * liftModularBasisVector basis (R ω))
  have hX1E :=
    locally_uniform_pair_iff.2 ⟨locally_uniform_fst_of_pair hXQ, hOu, hXQE.mono (determined_by_pair_left _ _) (determined_by_refl _)⟩
  have hQR :=
    (hRV.mono (determined_by_refl _) (fun _ _ h ↦ congrArg (fun b ↦ (mix (b.2.1 a) b.2.2,
        fun α : {α // α ≠ a} ↦ b.2.1 α)) h)).symm
  have hX2E : IsLocallyUniform (commonRefinement X2 (externalCoordinates F a)) :=
    (Indep.shearTransform hX1E hQR fun r ↦ Equiv.prodCongr
      (Equiv.addRight (reduceBasisCoords basis M (π * liftModularBasisVector basis r))) (Equiv.refl _)).1
  set I := updateModularSample F a X2
  have e2 : w.liftBasisVariable 1 (I a) = w.liftBasisVariable 1 X2 := lift_updated_sample_at_index _ F a X2
  have hpH' : NumberField.house (π : L) ≤ w.fieldConstant * (liftedRationalPrime p : ℕ) := by simpa [liftedRationalPrime] using hpH
  have hD : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hXt :=
    hRV.symm.mono (fun _ _ h ↦ congrArg (fun b ↦ mix (b.2.1 a) b.2.2) h)
      (fun _ _ h ↦ congrArg (fun r ↦ π * liftModularBasisVector basis r) h)
  have dB := mv _ _ hA1 hA1 hS1 hS1 (fun _ _ ↦ rfl) T1 I
    (fun α h ↦ (update_modular_sample_of_ne_heq F a X2 h).trans (update_modular_sample_of_ne_heq F a X1 h).symm) ρ R hrA
    (by simpa using hrG) (uniform_update_and_aux_of_external F a (locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hX1E, hRu, hQR⟩) ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongrRight fun _ ↦ Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm))))
    (uniform_update_of_external F a hX2E) π (by rw [K.frob, RingHom.mem_ker.1 hpk]; exact zero_pow p.1.P.2.ne_zero)
    ((Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) (by linarith)).trans hGB) (by
      rw [e1, e2]
      exact (ResiduePreservingResampling.prob_lift_translate_ne_add_le basis (locally_uniform_fst_of_pair hXQ) hXt fun ω j ↦ ((w.uniform_field_degree_estimates.house 1 _).1 j).trans
        (mul_le_mul_of_nonneg_left ((NumberField.house_mul_le _ _).trans (mul_le_mul hpH' (ShuktaAnalyticData.house_lift_modular_basis_vector_le w 1 (R ω))
          (NumberField.house_nonneg _) (by positivity))) hD)).trans hWrap)
  have hNM := (Nat.mul_div_cancel' hsN).symm
  have hX := fun ω j ↦ (ZMod.natCast_eq_natCast_iff' _ _ _).2 (radix_residue_val_mod_eq hsN hsM (F a ω) (R1 ω) j)
  set L0 := fun ω ↦ randomizedKernelLift basis π (K.Γ ^ 2) (N a) (X1 ω) (R ω) (Z' ω)
  obtain ⟨hL0u, hL0I⟩ := kernel_lift_uniform_and_indep p.1.ι basis hsp hNM hsM hsr hFa hX hJ hE.2.1
    (hkpI.mono (determined_by_refl _) (fun _ _ h ↦ congrArg (fun b ↦ ((b.1, fun α : {α // α ≠ a} ↦ b.2.1 α), b.2.1 a,
        mix (b.2.1 a) b.2.2)) h)) hE
  have dC := mvA I (Function.update F a L0)
    (fun α h ↦ by rw [Function.update_of_ne h]; exact (update_modular_sample_of_ne_heq F a X2 h).symm) _ Z' hNqA
    (by simpa using hNqG) (uniform_update_and_aux_of_external F a (locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hX2E, hZu,
      hHigh.mono (fun _ _ h ↦ congrArg (fun v ↦ (translateModularCoords basis (mix (v.1.2.1 a) v.1.2.2)
        (π * liftModularBasisVector basis v.2), fun α : {α // α ≠ a} ↦ v.1.2.1 α)) h) (determined_by_refl _)⟩) ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongrRight fun _ ↦ Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm))))
    (uniform_of_fiberwise_coordinate_update F a (locally_uniform_pair_iff.2 ⟨hL0u, hOu, hL0I.mono (determined_by_refl _) (determined_by_pair_right W _)⟩)) _ hp0 hls (by
      rw [Function.update_self, e2]
      exact (kernel_lift_wrap_prob_le basis π hNM hsM hZu
        (hHigh.mono (fun _ _ h ↦ congrArg (fun v ↦ (mix (v.1.2.1 a) v.1.2.2, v.2)) h)
          (determined_by_refl _)).symm).trans hErr)
  refine ⟨L0, hL0u, funext fun o ↦ kernel_lift_reduction_eq p.1.ι basis hsp hNM hsM (hX o) (R o) (Z' o), hL0I, ?_⟩
  rw [dist_comm] at dA
  linarith [(dist_triangle4 _ _ _ _).trans (add_le_add_three dC dB dA)]


end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
end
end
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Function DigitProbabilityLemmas ResiduePreservingResampling in
private theorem fixedUpdate {w : ShuktaAnalyticData L} {κ} [Fintype κ] [DecidableEq κ] {sc : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L}
    {e : κ → ℕ → ℝ → ℝ≥0} {b c : ℝ} (U : w.ApproximateProjectivePairFamily sc σ κ e b c)
    {N : κ → ℕ} [∀ α, NeZero (N α)] hN (F : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (a : κ)
    {l : DigitSampleSpace → modularBasisCoordinates w.D (N a)} (hl : IsLocallyUniform l) (ho : IsLocallyUniform (externalCoordinates F a)) :
    IsFixedOverVariable (commonRefinement l (externalCoordinates F a)) (U.projectiveFamilyBoxSum N hN (update F a l)) := by
  refine AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun i _ ↦ ?_
  have hi : IsLocallyUniform (update F a l i) ∧ IsDeterminedBy (update F a l i) (commonRefinement l (externalCoordinates F a)) := by
    rcases eq_or_ne i a with rfl | h
    · simpa using ⟨hl, determined_by_pair_left l (externalCoordinates F i)⟩
    · rw [update_of_ne h]
      exact ⟨(locally_uniform_pi_iff.1 ho).1 ⟨i, h⟩, fun _ _ e ↦ congrFun (congrArg Prod.snd e) ⟨i, h⟩⟩
  exact ((U.projectivePairAtModulus i (N i) _ _).fix _ hi.1).mono hi.2
end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
end
end
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Real IsLocallyUniform DigitProbabilityLemmas ReducedCoordinatePairingBounds Indep ProjectiveAssemblyLinearity

/-- The weighted sum of coordinate masses minus their errors is bounded by the reduced realization's pairing with the residue splice. -/
theorem sum_profile_mass_le_residue_splice (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α), IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ)) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (fixedEntryIndex α)) t) := by
  open Function Prod ValuedFiltration ResiduePreservingResampling FiniteDigitModels CoordinateResiduePairings
    ShuktaAnalyticData Finset Setoid Equiv FrobeniusShiftComparison.SpliceComplements ResidueSubtractionPairing in
  obtain ⟨c0, H⟩ := exists_indep_lift_with_same_residue hH
  refine ⟨c0, fun c hc cF w sc g b σ p κ _ _ K N _ hN hS X hL t _ ↦ ?_⟩
  apply le_trans _ $ sum_pairing_le_finset_box_pairing ..
  simp only [cone_pairing_smul_right]
  refine sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (t α).coe_nonneg
  classical
  have := w.extended_filtered_system_is_dense
  obtain ⟨hX, hE, hXE⟩ := locally_uniform_pair_iff.1 (uniform_coordinate_partition α hL)
  have hp := (primeDvdSquare K).trans (hS α).2.1
  let φ := AddMonoidHom.mk' (fun x : modularBasisCoordinates w.D (N α) ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x)) (ModularLiftReduction.map_modular_lift_add_of_dvd (w.binaryFormBasisPolynomial 1) p.1.ι hp)
  let Φ := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.trans ((QuotientAddGroup.quotientKerEquivRange φ).toEquiv.prodCongr (Fintype.equivFin _))
  let R := fun o ↦ (Φ (X α o)).2
  obtain ⟨-, hR, hi⟩ := locally_uniform_pair_iff.1 (locally_uniform_comp_equiv hX Φ)
  have hR : IsLocallyUniform R := hR
  have hrR : Indep (reduceModularSample p (X α)) R := hi.mono (fun _ _ ↦ congrArg Subtype.val) (determined_by_refl _)
  have hk : ker (commonRefinement (reduceModularSample p (X α)) R) = ker (X α) := by
    ext i j
    simp only [ker_def, commonRefinement, Prod.mk.injEq]
    exact ⟨fun h ↦ Φ.injective (Prod.ext (Subtype.ext h.1) h.2), fun h ↦ by simp [R, reduceModularSample, liftBasisVariable, h]⟩
  have hm : (Fintype.card φ.ker : ℝ) ≤ (N α : ℝ) ^ Fintype.card w.D := by
    exact_mod_cast (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq w.card_modular_basis_coordinates
  have hRE := hXE.mono hk.ge $ determined_by_refl _
  obtain ⟨L₀, hL0, hr, hI, hdist⟩ := H c hc cF w sc g b σ p κ K α N hN hS X hL R hR.1
    ((hRE.symm.box_assoc_on_compatible_points hrR).2.mono (determined_by_refl _) fun _ _ ↦ congrArg Prod.swap)
  have hi' := (hI.box_assoc_on_compatible_points (hRE.mono (FiniteDigitModels.determined_by_pair_right _ _) (determined_by_refl _))).2
  obtain ⟨B, hB, hBo⟩ := hR.exists_lift_of_slice_tuple_mem_up hi'

  have hO := block_top_and_opposite w.toNumberFieldLocalShuktaData B
  have hD := DigitBlock.compatible_of_generated_away_block (W := w.W)
    ((partitionFiltration_fixed_by_stabilizer hrR.1).complCoordPartition (block_compatible_of_factors_through hBo (hr ▸ fun _ _ h ↦ reduce_sample_eq_of_value_eq p _ (congrArg fst h))))
  have hT := sc.hundred_le_scale
  set T := sc.T
  have hNorm : radialNorm (w.reduceFiltration p (B.negateInput w.W)) ≤ T := by
    rw [(w.reduceFiltration_mean_eq p _).2, (opposite_box_norm_pairing_dist hO).1]
    nlinarith [radial_norm_nonneg (B.top w.W), show radialNorm (B.top w.W) ^ 2 ≤ T by
      rw [hB.top, norm_sq_partitionFiltration hR.1, hR.H, Fintype.card_fin]
      linarith [K.T_eq, le_self_pow₀ (K.outer_scale_ge_hundred.trans' (by norm_num)) (by decide : 30 ≠ 0), (hS α).2.2.2, (Real.log_le_log (by simpa using (R default).pos) hm).trans_eq (Real.log_pow _ _)]]
  have hfix := fixedUpdate K.U hN X α hL0 hE
  have hz := hO.pairing_opposite_eq_neg $ DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hBo)
  rw [hB.top, (pairing_joint_full_of_indep hi'.symm hfix).2, neg_zero] at hz
  have hcoord : logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - (sc.T ^ 5)⁻¹ ≤ conePairing (K.U.projectiveFamilyBoxSum N hN X) (kernelPartitionFiltration w.W (X α)) := by
    obtain ⟨Λ, hL', -⟩ := K.good κ N id injective_id hN
    have hU := locally_uniform_pi_iff.1 hL
    have ha := Λ.pairing_mass_error_le α _ $ hU.1 α
    rw [galoisProfileMass, Fintype.sum_eq_single σ fun τ ht ↦ by simp [extendSingleAutomorphismProfiles, ht, logTotalValuation], cone_pairing_comm] at ha
    simp only [extendSingleAutomorphismProfiles, ite_true, extend_id, logTotalValuation, sum_range_one] at ha ⊢
    rw [sum_eq_single_of_mem 0 (mem_range.2 sc.one_le_digit_depth) fun m _ hm ↦ by simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, hm]] at ha
    simp only [id] at hL'
    rw [← hL' _ hL, cone_pairing_comm]
    refine le_trans ?_ $ pairing_finset_box_fold ..
    rw [Fintype.sum_eq_single α fun γ hv ↦ (cone_pairing_comm _ _).trans (pairing_joint_full_of_indep hXE.symm ((Λ.fix γ _ (hU.1 γ)).mono fun _ _ h ↦ congrFun h ⟨γ, hv⟩)).2]
    linarith [(abs_le.1 ha).1]
  rw [← rational_filtration_pairing_bound _ p hrR.1, ← hO.box_box_opposite_cancel hD, (reduce_compatible_box_and_pairing _ p (finite_support_image_negate_input B)
    (by rw [hB.top]; exact finite_support_image_of_local_expansion hR.1) hO.symm hO.symm (hO.is_split_along_box hD hO.is_split_along_opposite_left).symm
    (by simpa using (reduced_scaled_block_pair_is_opposite _ p B 1).symm)).2.2, hB.top,
    ← (partition_joint_eq_box_of_indep hrR).1, kernelPartitionFiltration, hk, ← kernelPartitionFiltration]
  refine le_trans ?_ $ pairing_sum_le_pairing_box _ _ _
  unfold NumberFieldLocalShuktaData.reduceFiltration at hdist hNorm ⊢
  linarith [hcoord.trans ((w.res p).reduceFiltration_norm_eq _ _), hz.symm.trans_le ((w.res p).reduceFiltration_norm_eq _ _),
    (ShuktaAnalysis.cone_pairing_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul hdist hNorm (radial_norm_nonneg _) (dist_nonneg.trans hdist)),
    show (T ^ 5)⁻¹ + 6 * (4 * T ^ (-9 : ℤ)) * T ≤ T ^ (-4 : ℤ) by
      field_simp; nlinarith only [pow_le_pow_left₀ (by norm_num) hT 3, hT]]

/-- Bounds the reduced pairing against the original sample after a nonzero-residue shear by the explicit distance error times the square root of the scale. -/
theorem reduced_shear_pairing_le_error (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (shearNoiseModulus : ℕ) [NeZero shearNoiseModulus] (X : DigitSampleSpace → modularBasisCoordinates w.D (N α₀))
      (Y : DigitSampleSpace → modularBasisCoordinates w.D shearNoiseModulus), K.IsStrongFrobeniusModulus shearNoiseModulus → shearNoiseModulus * K.Γ ≤ N α₀ →
      IsLocallyUniform (fun o ↦ ((fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      fixedEntryIndex α₀ = w.translateBasisVariable 1 X (fun o ↦ u * w.liftBasisVariable 1 Y o) →
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (kernelPartitionFiltration (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  open Function ResiduePreservingResampling ModularLiftReduction RingHom CoordinateResiduePairings in
  obtain ⟨c0, H⟩ := exists_indep_lift_with_same_residue hH
  refine ⟨c0, fun c hc cF w sc g b σ p κ _ _ K a N _ hN hS F s _ X Y hs _ hU u hu _ hf ↦ ?_⟩
  let W := ResiduePreservingResampling.externalCoordinates F a
  let b := w.binaryFormBasisPolynomial 1
  obtain ⟨hW, hXY, hWXY⟩ := locally_uniform_pair_iff.1 hU
  obtain ⟨hX, hY, hiXY⟩ := locally_uniform_pair_iff.1 hXY
  have hi := hWXY.box_assoc_on_compatible_points hiXY
  have hall : IsLocallyUniform fun o i ↦ F i o := by
    have h : IsLocallyUniform (commonRefinement (F a) W) := by
      rw [hf]
      obtain ⟨hu, hi'⟩ := hi.2.shearTransform hX
        (fun z ↦ Equiv.addRight (reduceBasisCoords b (N a) (u * liftModularBasisVector b z.2)))
      exact locally_uniform_pair_iff.2 ⟨hu, hW, hi'.mono (determined_by_refl _) (determined_by_pair_left _ _)⟩
    simpa using uniform_of_fiberwise_coordinate_update F a h
  have hiR : Indep (reduceModularSample p (F a)) (commonRefinement X W) := by
    have hd := primeDvdSquare K
    have hp := hd.trans hs.2.1
    obtain ⟨_, -, e, he⟩ := exists_modular_residue_product_equiv b p.1.ι hp
    let ρ := Ideal.Quotient.mk (ker p.1.ι)
    have := Finite.of_surjective _ $ modular_lift_quotient_surjective b p.1.ι hp
    have := ker_isPrime p.1.ι
    have hr' : ρ u ≠ 0 := fun h ↦ hu $ by simpa [ρ] using congrArg p.1.ι.kerLift h
    let m := Equiv.ofBijective (ρ u * ·) (mul_right_injective₀ hr').bijective_of_finite
    refine (hi.1.symm.shearTransform hY (fun z ↦ e.symm.permCongr
      (Equiv.prodCongrLeft fun _ ↦ m.trans (.addLeft (ρ (liftModularBasisVector b z.2)))))).2.mono
      (fun o o' hh ↦ ?_) (determined_by_of_comp _ Prod.swap)
    simpa [reduceModularSample, hf, ShuktaAnalyticData.liftBasisVariable,
      ShuktaAnalyticData.translateBasisVariable, map_modular_lift_translate_of_dvd _ _ (hd.trans (hS a).2.1),
      m, he, ρ]
      using congrArg (fun x ↦ p.1.ι.kerLift (e x).1) hh
  obtain ⟨l, hL, -, hI, hd⟩ := H c hc cF w sc g _ σ p κ K a N hN hS F hall X hX.1 hiR
  refine (le_add_of_sub_left_le (cone_pairing_sub_le_norm_mul_dist ..)).trans (add_le_of_nonpos_of_le ?_ (mul_le_mul_of_nonneg (by rwa [dist_comm]) (le_sqrt_of_sq_le (by simpa [norm_sq_partitionFiltration hX.1, hX.H, K.projective_scale_parameters_eq] using (hN _).2.2)) dist_nonneg (sqrt_nonneg _)))
  have hfix := fixedUpdate K.U hN F a hL hW
  have h := (hI.box_assoc_on_compatible_points (hWXY.mono (determined_by_refl _) (determined_by_pair_left _ _)).symm).2
  have := w.extended_filtered_system_is_dense
  obtain ⟨B, hB, hOff⟩ := hX.exists_lift_of_slice_tuple_mem_up h
  have hr := (FrobeniusShiftComparison.AuxiliaryBlockOrthogonality.reduced_block_facts p hB
    (DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hOff))).2
  rw [hB.top, hB.top, (pairing_joint_full_of_indep h.symm hfix).2] at hr
  exact hr.le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
end
end
end
