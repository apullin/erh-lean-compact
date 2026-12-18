module

public import ERH.Amplification.SmoothedBumpApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

open Set Real in
/-- Establishes the single-channel Shukta approximation bound for the tiled window function on [j₁, j₂). -/
theorem approx_bound_tiled_window L [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 100 ≤ fixedEntryIndex → log S ≤ fixedEntryIndex → log G ≤ fixedEntryIndex → fixedEntryIndex ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * exp (j₁ * h) →
    (l * exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) ^ c ≤ Y → (l * exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) ^ 4 ≤ G →
    ω.HasPrimeSupportInClosedInterval ((l * exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) ^ c) (exp fixedEntryIndex) → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → log b ≤ 30 * fixedEntryIndex →
    w.ShiftData ω S 1 (fun _ : Unit ↦ q) → b ≤ q → log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.HasValuationTableEntry ω S 1 (fun _ (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ (tiledWindowProfile (fun x ↦ (iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ ↦ q)
      (z * (∫ μ, tiledWindowProfile (fun x ↦ (iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) x : ℝ)) η h l j₁ j₂ μ) + (l * exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) * (500 * z * h / η ^ 2 + fixedEntryIndex ^ c))
      (fixedEntryIndex ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c1, hc1⟩ := SmoothedDigitProfiles.approx_bound_single_bump L hP
  let c := c1 + 70
  use c
  intro w ω β S G T η h l z Y b q _ _ j1 j2 hreg data_const_le_T hL
    hLogarithmicScaleBound hGrowthUpperEstimate hLc hEta hContEps hInvEtaLeScale hh hh'
    hj hK hBaseScalePos hEmbeddedSizeBound hY hG hW hT hb hlb hFieldAdmissible hbq hqz hz X hX
  let g := iteratedTrimProfile T (nnrealTentBump η)
  let e x := (g x : ℝ)
  let F x := l * exp (x * h)
  let r : ℝ := kernelSupportRadius η h
  let A := F (j2 + r)
  let B := F (j1 - r)
  let s := Finset.Ico j1 j2
  let K : ℝ := (j2 - j1 : ℤ)
  let k := kernelGridNorm e η h
  let Q := T ^ c1
  have hS := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hFirstWitness : 1 ≤ T := by linarith
  have he := is_tiled_kernel_iter_trim_tent hEta hContEps hFirstWitness
  obtain ⟨hcard, hK1⟩ : s.card = K ∧ 1 ≤ K := by
    dsimp [s, K]
    norm_cast
    simp
    omega
  have hs : s.card ≤ S :=
    hcard ▸ hK.trans (sqrt_le_self_iff.mpr (.inr hS1))
  have hS4 := rpow_le_self_of_one_le hS1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hQ : T ^ c1 ≤ S := by
    grw [← hLc.trans hS4]
    gcongr
    omega
  have hF : Monotone F := by intro x y hxy; bound
  have hmax {j} (hj : j < j2) : F j ≤ A :=
    hF ((Int.cast_mono hj.le).trans (by bound))
  have h30 : S ^ 30 ≤ A := by
    grw [← hEmbeddedSizeBound.trans (hmax hj)]
    gcongr
    omega
  have hk : 1 ≤ k := by
    apply le_trans _ (eta_div_fifty_le_kernel_norm he hEta hContEps hh hh')
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let c0 := (k⁻¹).toNNReal
  have hc0 : ↑c0 = k⁻¹ := coe_toNNReal _ (by positivity)
  have hc : c0 ≤ 1 := toNNReal_le_one.2 (inv_le_one_of_one_le₀ hk)
  let γ j μ := g (μ / F j)
  have hm j : Measurable (γ j) :=
    (measurable_iterated_trim_tent η T).comp (measurable_id.div_const _)
  have hg x : g x ≤ 1 := by
    apply NNReal.coe_le_coe.1
    simp
    linarith only [he.val_le_half x]
  let p f (_ : Nat.Primes) (_ : Unit) := singleLevelDigitProfile f
  let f j μ := c0 * γ j μ
  have hsum_p (u : Finset ℤ) :
      (∑ j ∈ u, c0 • p (γ j)) = p (fun μ ↦ ∑ j ∈ u, f j μ) := by
    funext P α m μ
    cases m <;> simp [p, f, Finset.sum_apply, singleLevelDigitProfile]
  have adm {g} {C : NNReal} (hm : Measurable g) hb hC :=
    admissible_prime_weight_family hm C.2 hb hC le_rfl hS1
      (IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hS1 hFieldAdmissible.toRationalShuktaData)
  have hI1 : ∫ x, (iteratedTrimProfile T (nnrealTentBump η) x : ℝ) ≤ 1 := by
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
      ((integral_le_measure
        (fun x _ ↦ by exact_mod_cast hg x)
        (fun x hx ↦ (not_ne_iff.mp (mt (he.supp x) hx)).le)).trans ?_)
    rw [volume_Ioo]
    bound
  have hA j (hj : j ∈ s) :=
    let hj := Finset.mem_Ico.mp hj
    (hc1 c (by omega) w ω β S G T η (F j) A Y b q hreg
      data_const_le_T hL hLogarithmicScaleBound hGrowthUpperEstimate hLc hEta hContEps hInvEtaLeScale
      (hEmbeddedSizeBound.trans (hF (Int.cast_mono hj.1))) (hmax hj.2) hY hG hW hT hb hlb
      hFieldAdmissible hbq (hqz.trans hz) X hX
    ).smul_of_le_one_exact (by positivity) hreg.2.1
      (fun _ _ _ ↦ is_bounded_decreasing_single_level (hm j) ⟨1, fun _ ↦ hg _⟩) hc
  -- Apply the same admissibility argument to single tiles and to their full sum.
  have hadm (u : Finset ℤ) (hu : u.card ≤ S) :=
    (congrArg (HasBoundedPrimeDigitProfiles ω S 1) (hsum_p u)).mpr <|
      adm (Finset.measurable_sum u fun j _ ↦ (hm j).const_mul c0)
        (fun μ ↦ NNReal.coe_le_coe.2 (u.sum_le_card_nsmul (fun j ↦ f j μ) 1 (fun _ _ ↦ by bound)))
        (by simpa)
  have hAll := hadm s hs
  have reg {a} ha :=
    split_mismatch_prob_le_ratio w (β := β) (a := a) hS1 hreg.2.1 ha hFieldAdmissible hX
  -- At fixed X the join only requires a cost bound for each tile.
  have hsum := ShuktaAnalyticData.HasCubicRadiusDigitLift.joinVal hreg s hs
    (fun j _ ↦ by simpa using reg (hadm {j} (by simpa))) (reg hAll)
    (by
      intro j hj
      have hSA : S ≤ A := by grw [← h30]; bound
      apply le_trans _ hG
      grw [hI1, hqz, hz, hS4, hQ, hmax (Finset.mem_Ico.mp hj).2, hc, hSA]
      norm_num
      nlinarith only [hS, hSA, sq_nonneg (A ^ 2 - 2)])
    (by intros; bound) hA
  rw [hsum_p] at hsum hAll
  have hsum_coe μ : ∑ j ∈ s, f j μ = ∑ j ∈ s, e (μ / F j) / k := by
    simp [f, γ, e, hc0, div_eq_inv_mul]
  have ht μ : tiledWindowProfile e η h l j1 j2 μ ∈ Icc 0 1 := by
    unfold tiledWindowProfile
    split
    · exact discrete_window_mem_Icc he hEta hContEps hh hh' ..
    simp
  have htcoe μ := coe_toNNReal _ (ht μ).1
  have hLogRatioWindowLe : log (A / B) ≤ K * h + 1 := by
    have hrh : (r - 1) * h < η :=
      (lt_div_iff₀ hh).1 (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
    simp [A, B, F, K, mul_div_mul_left _ _ hBaseScalePos.ne', ← exp_sub]
    nlinarith only [hrh, hh', hEta, hContEps]
  have hdist : 0 ≤ 550 * h / η := by positivity
  have hAdmTiledWindow := adm (TiledWindowIntegral.measurable_tiled_window_profile ..).real_toNNReal
    (fun μ ↦ toNNReal_le_one.2 (ht μ).2) (by simpa)
  have hpow : 100 * T + 1 ≤ T ^ 70 := by
    grw [← pow_le_pow_right₀ hFirstWitness (by decide : 3 ≤ 70)]
    nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg T)]
  have hp : 1 ≤ Q := one_le_pow₀ hFirstWitness
  refine (hsum.of_profile_error_le_sq hAll hAdmTiledWindow (mul_nonneg hdist (sqrt_nonneg (K * h + 1))) (by
    intro P _
    simp [Cone.submoduleDimensionGap, p, singleLevelDigitProfile]
    rw [mul_pow, sq_sqrt (by positivity)]
    refine (SmoothedDigitProfiles.digit_error_le_log_integral
      (by positivity : 0 < B)
      ((hF (sub_le_self _ (by positivity))).trans (hmax hj)) hdist ?_ ?_).trans ?_
    · intro μ
      rw [hsum_coe, htcoe]
      exact SmoothedDigitProfiles.abs_sum_kernel_sub_tiled_window_le he hEta hContEps hh hh' hBaseScalePos ..
    · intro μ hpoint
      apply SmoothedDigitProfiles.mem_support_of_sum_kernel_ne_tiled he hEta hContEps hh hh' hBaseScalePos
      contrapose! hpoint
      exact NNReal.eq (by rwa [hsum_coe, htcoe])
    · gcongr)).mono ?_ ?_
  · have h2 := sum_exp_div_kernel_grid_norm_le he hEta hContEps hh hh' hBaseScalePos j1 j2
    have hmain := mul_le_mul hqz
      (sum_scaled_kernel_le_tiled_window he hEta hContEps hh hh' hBaseScalePos j1 j2)
      (by positivity) ((log_natCast_nonneg q).trans hqz)
    simp only [F, hc0, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hmain h2 ⊢
    linear_combination hmain + Q * h2 + 100 * A * Q * hInvEtaLeScale + A * Q * hpow + A * hp + h30
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    grw [hc, NNReal.coe_one]
    have h3 : 2 ≤ T ^ 70 := by linarith
    have h550 : 550 ≤ T ^ c := by
      rw [pow_add]
      nlinarith only [hp, hpow, hL]
    linear_combination one_le_mul_of_one_le_of_one_le hK1 hp / S + K * (Q / S) * h3 +
      h / η * √(K * h + 1) * h550

open scoped NumberField
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {σ : Type} [Fintype σ] [DecidableEq σ] in
theorem ShuktaAnalyticData.HasValuationTableEntry.of_reindexing {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasBoundedPrimeDigitProfiles ω S n a) {σ'} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β (fun α ↦ q' (eqv α)) B e) :
    w.HasValuationTableEntry ω S n (fun P ↦ a P ∘ eqv.symm) β q' B e := by
  intro X hX
  convert (h _ (DigitProbabilityLemmas.locally_uniform_comp_equiv hX
      (Equiv.piCongrLeft _ eqv).symm)).of_reindexing hst eqv
  grind

namespace ValuationTableReindex


/-- Reindexes a valuation-table entry along a bijection between finite channel index types. -/
theorem hasValuationTableEntry_reindex {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : ShuktaAnalyticData L}
    {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : HasBoundedPrimeDigitProfiles ω S n a) (hLevelLe : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β p B e) : w.HasValuationTableEntry ω S n a' β q B e := by
  obtain rfl := funext hp
  exact (h.of_reindexing hst eq).split_at_threshold (by aesop)

end ValuationTableReindex

open ShuktaAnalysis Shukta Shukta.DigitFiltrations MetricCone in
open Real in
/-- Splits a single-channel valuation-table entry into 2^h rescaled ramp-slice channels at the cost of a modulus factor. -/
theorem hasValuationTableEntry_dyadic_split (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G Θ B e : ℝ} {n h q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {β : L ≃ₐ[ℚ] L}
    (hreg : w.ShiftScaleData ω S G) (hh : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (hThetaLeS : Θ ≤ S)
    (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h)) (hFieldAdmissible : w.ShiftData ω S n fun _ : Fin (2 ^ h) ↦ q)
    (hShiftDataQ1 : w.ShiftData ω S n fun _ : Unit ↦ q₁) {a : Nat.Primes → ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, IsBoundedDecreasingDigitProfile n (a P)) (hProfileLeTheta : ∀ P ∈ ω.S, ∀ m μ, (a P m μ : ℝ) ≤ Θ)
    (hB : B + h * S ^ 46 ≤ G) (he : (2 : ℝ) ^ h * (e + 3 * h / S) ≤ 1)
    (hEntryAtEachLevel : w.HasValuationTableEntry ω S n (fun P (_ : Unit) ↦ a P) β (fun _ ↦ q₁) B e) :
    w.HasValuationTableEntry ω S n (fun P (α : Fin (2 ^ h)) m μ ↦ min 1 (toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - α))) β
      (fun _ ↦ q) ((2 : ℝ) ^ h / Θ * (B + h * S ^ 46)) ((2 : ℝ) ^ h / Θ * (e + 3 * h / S) + 1 / S) := by
  have hS := hreg.1.1
  have hS1 := hΘ.trans hThetaLeS
  have hTheta0 := zero_lt_one.trans_le hΘ
  have hcard := StepArithmetic.two_mul_scale_rpow_quarter_le (S := S) (by linarith)
  have hcost : 3 * S ^ 30 ≤ S ^ 46 := by
    grw [show 3 ≤ S by linarith, ← pow_succ']
    gcongr
    decide
  let cost (r : ℕ) := B + r * S ^ 46
  let err (r : ℕ) := e + 3 * r / S
  have he1 : err h ≤ 1 := by
    have : (1 : ℝ) ≤ 2 ^ h := by bound
    nlinarith
  have hlog := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hS1 hShiftDataQ1.toRationalShuktaData
  subst q₁
  let c0 := ⌈S ^ 20⌉₊
  let modulus k := q * c0 ^ k
  have hc0 : 0 < c0 := by positivity
  have : NeZero c0 := ⟨hc0.ne'⟩
  have hmod {σ} k (hk : k ≤ 2 * h) :
      w.ShiftData ω S n (fun _ : σ ↦ modulus k) := fun _ ↦ by
    refine ⟨le_trans ?_ (hShiftDataQ1 ()).1, fun P hP ↦ ((hFieldAdmissible 0).2 P hP).trans ?_⟩
    · dsimp [modulus]
      gcongr
      exact_mod_cast NeZero.pos _
    · norm_cast
      bound
  have hstep k : modulus k * S ^ 20 ≤ modulus (k + 1) := by
    simp [modulus, pow_succ _ k, ← mul_assoc]
    bound
  let width (r : ℕ) := Θ.toNNReal / 2 ^ r
  let layer r P (j : Fin (2 ^ r)) m μ := binomialLayer (width r) j (a P m μ)
  have hwidth r : width r ≤ S := by
    simp [width, hTheta0.le]
    grw [div_le_self hTheta0.le (one_le_pow₀ one_le_two), hThetaLeS]
  have hcards {r} (hr : r ≤ h) : 2 * ↑(Fintype.card (Fin (2 ^ r))) ≤ S := by
    simp
    grw [← hcard, ← hh]
    gcongr
    norm_num
  have hadm {r} (hr : r ≤ h) : HasBoundedPrimeDigitProfiles ω S n (layer r) := by
    exact ⟨fun P hP ↦ ⟨fun j ↦ (ha P hP).binomialLayer _ _, fun j m μ ↦
      (NNReal.coe_le_coe.2 (centered_val_inf_le_map _ _ _)).trans (hwidth r)⟩, by linarith [hcards hr], hlog⟩
  -- Each split consumes two factors of the modulus and halves the slice width.
  have hsplit : ∀ r ≤ h, w.HasValuationTableEntry ω S n (layer r)
      β (fun _ ↦ modulus (2 * (h - r))) (cost r) (err r) := by
    intro r hr
    induction r with
    | zero =>
      simp [cost, err]
      refine ValuationTableReindex.hasValuationTableEntry_reindex finOneEquiv.symm
        (fun _ ↦ rfl) ⟨fun P hP ↦ ⟨fun _ ↦ ha P hP, fun _ m μ ↦ (hProfileLeTheta P hP m μ).trans hThetaLeS⟩,
          by simpa, hlog⟩ ?_ hEntryAtEachLevel
      intro P hP j
      funext m μ
      have hx := NNReal.le_toNNReal_of_coe_le (hProfileLeTheta P hP m μ)
      simp [layer, width, binomialLayer, min_eq_right hx]
    | succ r ih =>
      let k := 2 * (h - (r + 1))
      have hr0 := Nat.le_of_succ_le hr
      have hA := hadm hr0
      have hG := le_trans (by positivity) hreg.1.2.1
      have hp0 : 0 ≤ S ^ 30 := by positivity
      have hinv : 0 ≤ 1 / S := by positivity
      have hr' : (r : ℝ) + 1 ≤ h := by exact_mod_cast hr
      have hb : cost r + S ^ 30 ≤ G := by linear_combination hB + S ^ 46 * hr' + hcost + 2 * hp0
      have he' : err r + 1 / S ≤ 1 := by linear_combination he1 + 3 / S * hr' + 2 * hinv
      have hI := ih hr0
      rw [show 2 * (h - r) = k + 2 by omega] at hI
      -- Split at the halved width, then lower both channel moduli together.
      have splitEntry := hI.split hreg hA (hcards hr0) (hmod _ (by omega)) (hmod (k + 1) (by omega))
        (fun _ ↦ hstep (k + 1)) (hwidth (r + 1)) (by linarith) (by linarith)
      have hAs := hA.split (hcards hr0) (width (r + 1))
      have reducedEntry := splitEntry.exists_three_step_width_amplification hreg hAs
        (by simpa [pow_succ, mul_two] using hcards hr)
        (by rintro (x | x) <;> exact hmod _ (by omega) x) (hmod k (by omega))
        (by rintro (x | x); exacts [(hstep k).trans (by simp; bound), hstep k])
        hb he'
      have hhalf : width r = 2 * width (r + 1) := by
        ring
      refine (ValuationTableReindex.hasValuationTableEntry_reindex (finPowTwoInterleaveEquiv r)
        (fun _ ↦ rfl) hAs ?_ reducedEntry).mono ?_ ?_
      · rintro P - (j | j) <;>
          simp [layer, hhalf, fin_pow_two_interleave_inl, fin_pow_two_interleave_inr,
            min_dyadic_slice_double_eq_even, sub_dyadic_slice_double_eq_odd]
      · push_cast [cost]
        linarith
      · push_cast [err]
        ring_nf
        rfl
  have hfinal := hsplit h le_rfl
  simp [modulus] at hfinal
  let c := (2 ^ h / Θ).toNNReal
  have hc : ↑c = 2 ^ h / Θ := coe_toNNReal _ (by positivity)
  have hA := hadm le_rfl
  have rescaled_dyadic_slice_eq_ramp (β : ℕ) (x : ℝ≥0) : ((2 : ℝ) ^ h / Θ).toNNReal * binomialLayer (Θ.toNNReal / 2 ^ h) β x =
        min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
    unfold binomialLayer
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_toNNReal']
    have h2 : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
    rw [max_eq_left hTheta0.le, max_eq_left h2, mul_min_of_nonneg _ _ h2, mul_max_of_nonneg _ _ h2]
    congr 2 <;> field_simp <;> simp
  have hscale := rescaled_dyadic_slice_eq_ramp
  have hs := hfinal.smul hreg hA
    (by rw [hc, div_le_iff₀ hTheta0]; nlinarith only [hΘ, hS, hcard, hh])
    ⟨fun P hP ↦ ⟨fun j ↦ ((hA.1 P hP).1 j).const_mul_of_profile_bound c, by aesop⟩, hA.2⟩
    hFieldAdmissible hB he1 (by rw [hc, div_mul_eq_mul_div, div_le_one hTheta0]; exact he.trans hΘ)
  rw [← hc]
  convert hs using 1
  aesop

theorem ShuktaAnalyticData.HasValuationTableEntry.mono_bounds {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' :=
  h.mono hB he

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
