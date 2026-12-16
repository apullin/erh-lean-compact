module

public import DigitFiltration.Profiles.SingleDigitSystems
public import DigitFiltration.Replication.RescaledBlocks
import DigitFiltration.Replication.WeightedBasisPairs
import DigitFiltration.Probability.StabilizerGeometry

/-! Identifies the single-digit measure with logarithmic measure for primes at least three using an irrational circle translation. -/

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]

open Set Real in
private theorem scale_mod_prime_measurable {p} c : Measurable (scaleModPrimePower p c) := by
  unfold scaleModPrimePower
  have h : Measurable fun μ : ℝ ↦ ⌊logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set Real Int in
private theorem pow_floor_logb_le_and_lt_mul {p : ℕ} [Fact p.Prime] {x} (hx : 0 < x) :
    (p : ℝ) ^ ⌊logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← rpow_intCast, ← le_logb_iff_rpow_le hp hx]
    exact floor_le _
  · rw [← rpow_intCast, ← rpow_add_one (by positivity), ← logb_lt_iff_lt_rpow hp hx]
    exact lt_floor_add_one _

open Set in
private theorem scale_mod_prime_in_interval_of_mul_pos {p : ℕ} [Fact p.Prime] {c μ} (h : 0 < c * μ) : scaleModPrimePower p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := pow_floor_logb_le_and_lt_mul (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold scaleModPrimePower
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem scale_mod_prime_preserves_interval {p : ℕ} [Fact p.Prime] {c μ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    scaleModPrimePower p c μ ∈ Ico 1 (p : ℝ) :=
  scale_mod_prime_in_interval_of_mul_pos (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem comp_scale_mod_prime_isDigitWeight {p : ℕ} [Fact p.Prime] {γ} (hγ : IsDigitWeight p γ) {c}
    (hc : 0 < c) : IsDigitWeight p (γ ∘ scaleModPrimePower p c) := by
  refine ⟨hγ.1.comp (scale_mod_prime_measurable c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, scale_mod_prime_preserves_interval hc hμ, rfl⟩



open Finset in
/-- In a flat cone, the pairing of two finite convolutions is the double sum of the componentwise pairings. -/
private theorem pairing_finset_box_finset_box {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ τ}
    {s} {t} {u : σ → X} {v : τ → X} {K : Set X} (hK : IsFlatSubcone K)
    (hu : ∀ i ∈ s, u i ∈ K) (statusFlagWeight : ∀ j ∈ t, v j ∈ K) :
    conePairing (finsetBoxFold s u) (finsetBoxFold t v) = ∑ i ∈ s, ∑ j ∈ t, conePairing (u i) (v j) := by
  rw [hK.pairing_finset_box_fold (hK.finset_box_fold_mem_cone hu) statusFlagWeight, sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [cone_pairing_comm, hK.pairing_finset_box_fold (statusFlagWeight j hj) hu]
  exact sum_congr rfl fun i _ ↦ cone_pairing_comm _ _


open Set Set ZMod in
private theorem exists_unique_residue_index_fiber {p N : ℕ} [NeZero p] (hN : N = p) c :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, ext fun i ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact natCast_zmod_val c

open Set AlphabetFamily PMF ENNReal MeasurableSet in
private theorem joint_uniform_digits_of_injective {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (digitCoordinate p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : IsLocallyUniform fun ω α ↦ tensorFunctional p (n α) ω := by
  classical
  have two := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α ↦ digitCoordinate p (n α), fun ω ω' h ↦ funext fun α ↦ ?_⟩, fun c ↦ ?_⟩
  · simp only [tensorFunctional]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α ↦ digitCoordinate p (n α)
  set T : (m : RichIndex) → Set (Fin (size m)) :=
    fun m ↦ {i | ∀ α, digitCoordinate p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have hScaledSetEquality : {ω : DigitSampleSpace | (fun α ↦ tensorFunctional p (n α) ω) = c} = (S : Set RichIndex).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, tensorFunctional, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α ↦ h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (uniformOfFintype (Fin (size (digitCoordinate p (n α))))).toMeasure
      (T (digitCoordinate p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (digitCoordinate p (n α)) = {i : Fin (size (digitCoordinate p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h α rfl, fun h β hβ ↦ hn (hnm hβ) ▸ h⟩
    have hsize : size (digitCoordinate p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := exists_unique_residue_index_fiber hsize (c α)
    rw [hT, hj, toMeasure_apply_singleton _ _ (singleton _),
      uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α ↦ digitCoordinate p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h ↦ hn (hnm h)
  rw [uniformEventProb, hScaledSetEquality, Measure.real, digitProductMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [toReal_pow, toReal_inv, toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem canonical_basis_linear_digit_eq_coord {p} k :
    constraintProjection p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = tensorFunctional p k := by
  funext ω
  simp [constraintProjection]

open Set in
private theorem canonical_coordinate_digit_uniform {p : ℕ} [Fact p.Prime] k :
    IsLocallyUniform (tensorFunctional p k) := by
  rw [← canonical_basis_linear_digit_eq_coord]
  exact DigitReplication.uniform_linear_digit_of_ne_zero _ (by simp)

open Set in
private theorem uniform_variables_have_same_law {Γ} [Fintype Γ] {Z Z' : DigitSampleSpace → Γ} (h : IsLocallyUniform Z) (h' : IsLocallyUniform Z') :
    HasSameLaw Z Z' :=
  fun c ↦ (h.2 c).trans (h'.2 c).symm

open Set Real in
private theorem log_scale_mod_prime_formula {p : ℕ} [Fact p.Prime] {c μ} (h : 0 < c * μ) :
    log (scaleModPrimePower p c μ) = log (c * μ) - ⌊logb p (c * μ)⌋ * log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold scaleModPrimePower
  rw [log_div h.ne' (by positivity), log_zpow]

open Set in
private theorem ae_mem_interval_of_compl_null {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem isClosed_translationStabilizer {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f ↦ isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x ↦ f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
/-- This is the additive subgroup of circle translations preserving the given measure. -/
private def translationStabilizer {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x ↦ a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
/-- A finite circle measure invariant by a translation with dense integer orbit equals volume when its mass equals the period. -/
private theorem measure_eq_volume_of_dense_translation {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ ↦ n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (hTotalValuationComparison : ν univ = ENNReal.ofReal L) : ν = volume := by
  have hPointwiseSquaredBound : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ ↦ n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (translationStabilizer ν).zsmul_mem (hν) n
    intro g
    have := (isClosed_translationStabilizer ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨hPointwiseSquaredBound⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) ↦ μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, hTotalValuationComparison] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurable_logToPrimeCircle {p} : Measurable (DigitReplication.logToPrimeCircle p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurable_expCircleRepresentative {p : ℕ} [Fact p.Prime] : Measurable (DigitReplication.expCircleRepresentative p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set Real in
private theorem log_mem_Ico_log_prime {p : ℕ} {μ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    log μ ∈ Ico 0 (0 + log p) :=
  ⟨log_nonneg hμ.1, by rw [zero_add]; exact log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set Real DigitReplication AddCircle in
private theorem expCircleRepresentative_logToPrimeCircle {p : ℕ} [Fact p.Prime] {μ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    expCircleRepresentative p (logToPrimeCircle p μ) = μ := by
  show exp ((equivIco (log p) 0 (log μ : AddCircle (log p))) : ℝ) = μ
  rw [equivIco_coe_of_mem (log_mem_Ico_log_prime hμ), exp_log (by linarith [hμ.1])]

open Set Measure DigitReplication in
private theorem map_log_circle_then_exp_eq {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (logToPrimeCircle p)).map (expCircleRepresentative p) = m := by
  rw [map_map measurable_expCircleRepresentative measurable_logToPrimeCircle]
  conv_rhs => rw [← map_id (μ := m)]
  exact map_congr ((ae_mem_interval_of_compl_null hm).mono fun μ hμ ↦ expCircleRepresentative_logToPrimeCircle hμ)

open Set Real DigitReplication AddCircle in
private theorem logToPrimeCircle_scale_eq_add {p : ℕ} [Fact p.Prime] {c μ} (hc : 0 < c) (hμ : 0 < μ) :
    logToPrimeCircle p (scaleModPrimePower p c μ) = logToPrimeCircle p c + logToPrimeCircle p μ := by
  show ((log (scaleModPrimePower p c μ) : ℝ) : AddCircle (log p)) = (log c : AddCircle _) + (log μ : AddCircle _)
  rw [log_scale_mod_prime_formula (mul_pos hc hμ), log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, coe_sub,
    coe_add, QuotientAddGroup.mk_zsmul, coe_period, zsmul_zero, sub_zero]

open Set Measure ENNReal in
private theorem logDigitMeasure_map_log {p : ℕ} [Fact p.Prime] :
    (logDigitMeasure p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [map_apply Real.measurable_log hs, restrict_apply hs]
  unfold logDigitMeasure
  rw [withDensity_apply _ (Real.measurable_log hs), restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_mem_Ico_log_prime hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos x), ← ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ofReal_one]

open Set Real in
private theorem map_logDigitMeasure_circle_eq_volume {p : ℕ} [Fact p.Prime] : (logDigitMeasure p).map (DigitReplication.logToPrimeCircle p) = volume := by
  have h : DigitReplication.logToPrimeCircle p = ((↑) : ℝ → AddCircle (log p)) ∘ log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' measurable_log, logDigitMeasure_map_log,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (log p) 0).map_eq

open Set AddCircle Fact Nat in
/-- For primes at least three, the integer multiples of the logarithmic circle point of the square root of two are dense. -/
private theorem dense_zsmul_log_circle_sqrt_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ ↦ n • DigitReplication.logToPrimeCircle p √2 := by
  rw [denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← coe_nsmul, coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (out : p.Prime).one_lt
  have hBarycenterTranslationEq := Real.log_pos hp1
  have hLowerEstimate := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hIndexPos : 0 < k := by
    by_contra hIndexPos
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hIndexPos
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' hBarycenterTranslationEq.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using hIndexPos.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := le_of_dvd two_pos ((out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set DigitReplication Function Finsupp SingleDigitFiltrationSystem Finset RankedSubspaceSystem in
/-- The weight square integral for the single-digit measure is invariant under normalized scaling by the square root of two. -/
private theorem integral_weight_sq_scale_sqrt_two {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)
    {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ scaleModPrimePower p √2) μ : ℝ) * (γ ∘ scaleModPrimePower p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a ↦ ⟨fun k ↦ 2 * k + a.2, fun k k' h ↦ by simp only at h; omega⟩
  have hs : HasLeaveOneOutProjection fun _ : Unit ↦ Embedding.refl ℕ :=
    fun a b hab ↦ (hab (Subsingleton.elim a b)).elim
  have ht : HasLeaveOneOutProjection t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    exists_common_model_for_digit_replication (q := fun _ : Unit ↦ 2) (fun _ ↦ two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : IsDigitWeight p (γ ∘ scaleModPrimePower p √2) := comp_scale_mod_prime_isDigitWeight hγ (by positivity)
  have hScaledBasisRealization : ∀ l : ℕ, (D.B (Embedding.refl ℕ)).F (γ ∘ scaleModPrimePower p √2) (single l 1) =
      D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (tensorFunctional p l) := fun l ↦ by
    rw [D.link _ _ _ hγ' (by simp), canonical_basis_linear_digit_eq_coord]
  have hind : LinearIndependent (ZMod p) ![(single 0 1 : DigitVector p), single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h ↦
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have hOrthogonalPairings := DigitFiltrationModel.pairing_F_F_eq_zero_of_independent (D.B (Embedding.refl ℕ)) hγ' hγ' hind
  simp only [hScaledBasisRealization] at hOrthogonalPairings
  obtain ⟨K, hK, hmem, -⟩ := flat D (E := fun l : Fin 2 ↦ tensorFunctional p l)
    (joint_uniform_digits_of_injective coordinate_index_injective Fin.val_injective)
  have hsum : conePairing (finsetBoxFold univ fun l : Fin 2 ↦ D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (tensorFunctional p l))
      (finsetBoxFold univ fun l : Fin 2 ↦ D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (tensorFunctional p l)) =
      2 * ∫ μ, ((γ ∘ scaleModPrimePower p √2) μ : ℝ) * (γ ∘ scaleModPrimePower p √2) μ ∂D.m := by
    rw [pairing_finset_box_finset_box hK (fun i _ ↦ hmem _ i hγ') (fun i _ ↦ hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hOrthogonalPairings, cone_pairing_comm _ (D.specialFiberSingleDigitFiltration _ (tensorFunctional p 0)),
      cone_pairing_eq_joint_moment D hγ' hγ' (canonical_coordinate_digit_uniform _)]
    ring
  have e := (map_filtration_pairing φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (map_filtration_pairing ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, cone_pairing_smul_smul, cone_pairing_eq_joint_moment D hγ hγ (canonical_coordinate_digit_uniform _)] at e
  have hRepresentativeConstraint : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l ↦ by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [hRepresentativeConstraint, Nat.cast_ofNat] at e
  have hComplexSumBound : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, hComplexSumBound]
  ring

open DigitReplication RankedSubspaceSystem in
set_option linter.unusedSectionVars false in
theorem SingleDigitFiltrationSystem.finitePower (D : SingleDigitFiltrationSystem W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → DigitSampleSpace → ZMod p} {E' : (Σ α, Fin (q α)) → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α ↦ E α ω)
    (hPointwiseCompatibility : IsLocallyUniform fun ω a ↦ E' a ω) : ∃ (M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubspaceSystem.Hom W.M.toSubspaceSystem)
      (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (φ.app Unit S) = subspaceRank S)
      (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (ψ.app Unit S) = subspaceRank S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // IsDigitWeight p γ} → M₀.F), ValuedFiltration.IsCompatibleOppositeFamily x x' ∧ ∀ α γ,
        mapFiltration φ hφ (x (α, γ)) = D.specialFiberSingleDigitFiltration γ.1 (E α) ∧ mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • finsetBoxFold Finset.univ fun l ↦ D.specialFiberSingleDigitFiltration (γ.1 ∘ scaleModPrimePower p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := coordinate_index_injective (p := p)
  obtain ⟨s, hs⟩ := exists_disjoint_coordinate_embeddings σ
  obtain ⟨t, ht⟩ := exists_disjoint_coordinate_embeddings ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := exists_common_model_for_digit_replication hq hs ht D
  obtain ⟨g, hg⟩ := conj' (joint_uniform_digits_of_injective hnm (HasLeaveOneOutProjection.injective_app_of_rank_preserving hs)).1 hE.1
    (uniform_variables_have_same_law (joint_uniform_digits_of_injective hnm (HasLeaveOneOutProjection.injective_app_of_rank_preserving hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (joint_uniform_digits_of_injective hnm (HasLeaveOneOutProjection.injective_app_of_rank_preserving ht)).1 hPointwiseCompatibility.1
    (uniform_variables_have_same_law (joint_uniform_digits_of_injective hnm (HasLeaveOneOutProjection.injective_app_of_rank_preserving ht)) hPointwiseCompatibility)
  have hOriginalDigitsAligned : ∀ α, E α = renameDigits g (tensorFunctional p (s α 0)) := fun α ↦ funext fun ω ↦ (congrFun (congrFun hg ω) α).symm
  have hReplicatedDigitsAligned :=
    fun a ↦ funext fun ω ↦ (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S ↦ (W.subspace_action_preserves_rank g Unit _).trans (hφ S),
    fun S ↦ (W.subspace_action_preserves_rank g' Unit _).trans (hψ S), x, x', hc, fun α γ ↦ ⟨?_, ?_⟩⟩
  · change g • mapFiltration φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (canonical_coordinate_digit_uniform _), hOriginalDigitsAligned]
  · change g' • mapFiltration ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, FilteredSubspaceSystem.smul_eq_act_on_filtration, W.filtration_action_nnreal_smul]
    congr 1
    refine (map_filtration_finset_box _ _ _ _).trans (congrArg _ (funext fun l ↦ ?_))
    rw [hReplicatedDigitsAligned]
    exact D.eqv _ (comp_scale_mod_prime_isDigitWeight γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (canonical_coordinate_digit_uniform _)

open Set DigitReplication Measure Set in
/-- A finite measure supported on the prime interval with logarithmic mass and invariant under normalized square-root-of-two scaling is the logarithmic measure. -/
theorem measure_eq_log_of_sqrt_two_invariant (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real univ = Real.log p) (h : m.map (scaleModPrimePower p √2) = m) : m = logDigitMeasure p := by
  have hinv : (m.map (logToPrimeCircle p)).map (logToPrimeCircle p √2 + ·) =
      m.map (logToPrimeCircle p) := by
    rw [map_map (measurable_const_add _) measurable_logToPrimeCircle]
    conv_rhs => rw [← h]
    rw [map_map measurable_logToPrimeCircle (scale_mod_prime_measurable _)]
    refine map_congr ((ae_mem_interval_of_compl_null h0).mono fun μ hμ ↦ ?_)
    exact (logToPrimeCircle_scale_eq_add (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have hNormalizationStep : m.map (logToPrimeCircle p) univ = ENNReal.ofReal (Real.log p) := by
    rw [map_apply measurable_logToPrimeCircle MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := measure_eq_volume_of_dense_translation (dense_zsmul_log_circle_sqrt_two hp) _ hinv hNormalizationStep
  calc m = (m.map (logToPrimeCircle p)).map (expCircleRepresentative p) := (map_log_circle_then_exp_eq h0).symm
    _ = ((logDigitMeasure p).map (logToPrimeCircle p)).map (expCircleRepresentative p) := by
      rw [hvol, map_logDigitMeasure_circle_eq_volume]
    _ = logDigitMeasure p := map_log_circle_then_exp_eq log_measure_compl_interval

open Set in
/-- The common single-digit measure agrees with the logarithmic measure for primes at least three. -/
theorem SingleDigitFiltrationSystem.digit_measure_eq_logDigitMeasure (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) : D.m = logDigitMeasure p := by
  obtain ⟨hfin, hsupp, hTotalValuationComparison⟩ := SingleDigitFiltrationSystem.digit_measure_finite_support_mass D
  refine measure_eq_log_of_sqrt_two_invariant hp D.m hsupp hTotalValuationComparison ?_
  have hNormalizedWeightCondition := scale_mod_prime_measurable (p := p) √2
  ext A hA
  have hγ : IsDigitWeight p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integral_weight_sq_scale_sqrt_two D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ scaleModPrimePower p √2 = (scaleModPrimePower p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : scaleModPrimePower p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (hNormalizedWeightCondition hA)] at key
  rw [Measure.map_apply hNormalizedWeightCondition hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end Shukta.DigitFiltrations
