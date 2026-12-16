module

public import Shukta.DigitFiltration.WeightedDigitReplication

/-! Identifies the logarithmic digit measure, proves Gaussian moment bounds, and uses prime-power window filtrations and signed basis models to compare shears with carryless combinations. -/

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]

open Set Real in
private theorem scale_mod_prime_measurable {p} c : Measurable (scaleModPrimePower p c) := (measurable_const.mul measurable_id).div (measurable_from_top.comp (Int.measurable_floor.comp ((measurable_log.comp (measurable_const_mul c)).div_const _)))

open Set Real Int in
private theorem pow_floor_logb_le_and_lt_mul {p : ℕ} [Fact p.Prime] {x} (hx : 0 < x) :
    (p : ℝ) ^ ⌊logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← rpow_intCast, ← le_logb_iff_rpow_le hp hx]
    bound
  · rw [← rpow_intCast, ← rpow_add_one (by positivity), ← logb_lt_iff_lt_rpow hp hx]
    simp

open Set in
private theorem scale_mod_prime_in_interval_of_mul_pos {p : ℕ} [Fact p.Prime] {c μ} (h : 0 < c * μ) : scaleModPrimePower p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := pow_floor_logb_le_and_lt_mul (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    nlinarith
  unfold scaleModPrimePower
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    simp_all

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
  constructor
  · rintro rfl
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
  simp_all

open Set AlphabetFamily PMF ENNReal MeasurableSet in
private theorem joint_uniform_digits_of_injective {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (digitCoordinate p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : IsLocallyUniform fun ω α ↦ tensorFunctional p (n α) ω := by
  classical
  have two := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α ↦ digitCoordinate p (n α), fun ω ω' h ↦ funext fun α ↦ ?_⟩, fun c ↦ ?_⟩
  · simp [tensorFunctional]
    simp_all
  set S := Finset.univ.image fun α ↦ digitCoordinate p (n α)
  set T : (m : RichIndex) → Set (Fin (size m)) :=
    fun m ↦ {i | ∀ α, digitCoordinate p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have hScaledSetEquality : {ω : DigitSampleSpace | (fun α ↦ tensorFunctional p (n α) ω) = c} = (S : Set RichIndex).pi T := by
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and, funext_iff, tensorFunctional, T]
    grind
  have factor : ∀ α, (uniformOfFintype (Fin (size (digitCoordinate p (n α))))).toMeasure
      (T (digitCoordinate p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (digitCoordinate p (n α)) = {i : Fin (size (digitCoordinate p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      grind
    have hsize : size (digitCoordinate p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := exists_unique_residue_index_fiber hsize (c α)
    simp_all
  rw [uniformEventProb, hScaledSetEquality, Measure.real, digitProductMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ of_discrete),
    Finset.prod_image (fun a _ b _ h ↦ hn (hnm h))]
  simp_all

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
  bound

open Set in
open scoped BoundedContinuousFunction in
private theorem isClosed_translationStabilizer {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp 
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      simp_all
  rw [key]
  refine isClosed_iInter fun f ↦ isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x ↦ f (g + x)) (by fun_prop) isCompact_univ
  simp_all

open Set in
/-- This is the additive subgroup of circle translations preserving the given measure. -/
private def translationStabilizer {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp at *
    have : (fun x ↦ a + b + x) = (a + ·) ∘ (b + ·) := by simp
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    simp

open Set in
/-- A finite circle measure invariant by a translation with dense integer orbit equals volume when its mass equals the period. -/
private theorem measure_eq_volume_of_dense_translation {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ ↦ n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (hTotalValuationComparison : ν univ = ENNReal.ofReal L) : ν = volume := by
  have : ν.IsAddLeftInvariant := ⟨(by
    have hsub : range (fun n : ℤ ↦ n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (translationStabilizer ν).zsmul_mem hν n
    intro g
    have := (isClosed_translationStabilizer ν).closure_subset_iff.mpr hsub
    aesop)⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ ↦ μ univ) hs
    simp [AddCircle.measure_univ, hTotalValuationComparison] at h
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by simpa
    have := (ENNReal.mul_left_inj (by simpa using (Fact.out : 0 < L)) ENNReal.ofReal_ne_top).mp h'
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
  ⟨log_nonneg hμ.1, by rw [zero_add]
                       exact log_lt_log (by grind) hμ.2⟩

open Set Real DigitReplication AddCircle in
private theorem expCircleRepresentative_logToPrimeCircle {p : ℕ} [Fact p.Prime] {μ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    expCircleRepresentative p (logToPrimeCircle p μ) = μ := by
  show exp ((equivIco (log p) 0 (log μ : AddCircle (log p))) : ℝ) = μ
  rw [equivIco_coe_of_mem (log_mem_Ico_log_prime hμ), exp_log (by grind)]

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
  rw [map_apply Real.measurable_log hs, restrict_apply hs]
  unfold logDigitMeasure
  rw [withDensity_apply _ (Real.measurable_log hs), restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_mem_Ico_log_prime hxI⟩, Real.exp_log (by grind)⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simp_all, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := by simp_all
        _ = p := Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)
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
  have hn' : (0 : ℝ) < n := by simp_all
  have hIndexPos : 0 < k := by
    by_contra hIndexPos
    have hk' : (k : ℝ) ≤ 0 := by simp_all
    nlinarith
  lift k to ℕ using hIndexPos.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    grind
  have := le_of_dvd two_pos ((out : p.Prime).dvd_of_dvd_pow (by
    rw [← cast_inj.mp heq]
    aesop))
  omega

open Set DigitReplication Function Finsupp SingleDigitFiltrationSystem Finset RankedSubspaceSystem in
/-- The weight square integral for the single-digit measure is invariant under normalized scaling by the square root of two. -/
private theorem integral_weight_sq_scale_sqrt_two {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)
    {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ scaleModPrimePower p √2) μ : ℝ) * (γ ∘ scaleModPrimePower p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a ↦ ⟨fun k ↦ 2 * k + a.2, fun k k' h ↦ by simp_all⟩
  have hs : HasLeaveOneOutProjection fun _ : Unit ↦ Embedding.refl ℕ :=
    by simp
  have ht : HasLeaveOneOutProjection t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    grind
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
  simp [hScaledBasisRealization] at hOrthogonalPairings
  obtain ⟨K, hK, hmem, -⟩ := flat D (E := fun l : Fin 2 ↦ tensorFunctional p l)
    (joint_uniform_digits_of_injective coordinate_index_injective Fin.val_injective)
  have hsum : conePairing (finsetBoxFold univ fun l : Fin 2 ↦ D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (tensorFunctional p l))
      (finsetBoxFold univ fun l : Fin 2 ↦ D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (tensorFunctional p l)) =
      2 * ∫ μ, ((γ ∘ scaleModPrimePower p √2) μ : ℝ) * (γ ∘ scaleModPrimePower p √2) μ ∂D.m := by
    rw [pairing_finset_box_finset_box hK (fun i _ ↦ hmem _ i hγ') (fun i _ ↦ hmem _ i hγ')]
    simp [Fin.sum_univ_two, hOrthogonalPairings, cone_pairing_comm _ (D.specialFiberSingleDigitFiltration _ (tensorFunctional p 0)), cone_pairing_eq_joint_moment D hγ' hγ' (canonical_coordinate_digit_uniform _)]
    ring
  have e := (map_filtration_pairing φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (map_filtration_pairing ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, cone_pairing_smul_smul, cone_pairing_eq_joint_moment D hγ hγ (canonical_coordinate_digit_uniform _)] at e
  have hRepresentativeConstraint : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := by decide
  simp only [hRepresentativeConstraint, Nat.cast_ofNat] at e
  have hComplexSumBound : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    simp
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
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S ↦ (W.subspace_action_preserves_rank g Unit _).trans (hφ S),
    fun S ↦ (W.subspace_action_preserves_rank g' Unit _).trans (hψ S), x, x', hc, fun α γ ↦ ⟨?_, ?_⟩⟩
  · change g • mapFiltration φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (canonical_coordinate_digit_uniform _), hOriginalDigitsAligned]
  · change g' • mapFiltration ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, FilteredSubspaceSystem.smul_eq_act_on_filtration, W.filtration_action_nnreal_smul]
    congr 1
    refine (map_filtration_finset_box _ _ _ _).trans (congrArg _ (funext fun l ↦ ?_))
    rw [(fun a ↦ funext fun ω ↦ (congrFun (congrFun hg' ω) a).symm)]
    exact D.eqv _ (comp_scale_mod_prime_isDigitWeight γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (canonical_coordinate_digit_uniform _)

open Set DigitReplication Measure Set in
/-- A finite measure supported on the prime interval with logarithmic mass and invariant under normalized square-root-of-two scaling is the logarithmic measure. -/
theorem measure_eq_log_of_sqrt_two_invariant (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real univ = Real.log p) (h : m.map (scaleModPrimePower p √2) = m) : m = logDigitMeasure p := by
  have hNormalizationStep : m.map (logToPrimeCircle p) univ = ENNReal.ofReal (Real.log p) := by
    rw [map_apply measurable_logToPrimeCircle MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := measure_eq_volume_of_dense_translation (dense_zsmul_log_circle_sqrt_two hp) _ (by
    rw [map_map (measurable_const_add _) measurable_logToPrimeCircle]
    conv_rhs => rw [← h]
    rw [map_map measurable_logToPrimeCircle (scale_mod_prime_measurable _)]
    refine map_congr ((ae_mem_interval_of_compl_null h0).mono fun μ hμ ↦ ?_)
    exact (logToPrimeCircle_scale_eq_add (Real.sqrt_pos.mpr two_pos) (by grind)).symm) hNormalizationStep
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
  have key := integral_weight_sq_scale_sqrt_two D (⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩
                                                                                        by_cases h : μ ∈ A <;> simp [h]⟩⟩)
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ scaleModPrimePower p √2 = (scaleModPrimePower p √2 ⁻¹' A).indicator 1 := rfl
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (hNormalizedWeightCondition hA)] at key
  rw [Measure.map_apply hNormalizedWeightCondition hA]
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem IsDigitWeight.profile_value_bound {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ ↦ (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, hϱ⟩ := h.2
  exact MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ
    ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ ↦ by simpa using hϱ ⟨μ, hμ, rfl⟩)
theorem isDigitWeight_simpleFunc (f : SimpleFunc ℝ ℝ≥0) : IsDigitWeight p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩
open Set SimpleFunc in
/-- Every digit weight admits nonnegative simple-function approximations whose squared integral error tends to zero under a finite measure supported on the prime interval. -/
theorem IsDigitWeight.exists_simpleFunc_weight_L2_approx {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n ↦ ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := approxOn γ h.1 univ 0 (mem_univ _)
  refine ⟨f, (by simp : ∫ μ, ((γ μ : ℝ) - γ μ) ^ 2 ∂m = 0) ▸
    tendsto_integral_of_dominated_convergence
    (fun μ ↦ (γ μ : ℝ) ^ 2) (fun n ↦ by have := h.1; fun_prop) (h.profile_value_bound hm).integrable_sq
    (fun n ↦ Eventually.of_forall fun μ ↦ ?_)
    (Eventually.of_forall fun μ ↦ ((NNReal.continuous_coe.tendsto _).comp
      (tendsto_approxOn h.1 (mem_univ (0 : ℝ≥0)) (x := μ) (by simp))
        |>.sub_const _).pow 2)⟩
  have h' := edist_approxOn_le h.1 (mem_univ (0 : ℝ≥0)) μ n
  simp only [edist_dist, NNReal.dist_eq] at h'
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs (γ μ : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using h') 2

open MetricCone CompleteCAT0Space

section IsLocallyUniform

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → Γ}

theorem IsLocallyUniform.trivialObject (hE : IsLocallyUniform fun ω α ↦ E α ω) α : IsLocallyUniform (E α) := (locally_uniform_pi_iff.mp hE).1 α

theorem IsLocallyUniform.of_reindexing [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {i : τ → σ} (hi : Function.Injective i) : IsLocallyUniform fun ω t ↦ E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t ↦ x (i t), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact IsLocallyUniform.comp hE (equal_fiber_sizes_of_surjective_add_hom f fun y ↦
    ⟨Function.extend i y 0, funext fun t ↦ hi.extend_apply y 0 t⟩)

theorem IsLocallyUniform.indep_uniform_coord_of_excluded_index (hE : IsLocallyUniform fun ω α ↦ E α ω) {a} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t ↦ E (i t) ω :=
  Indep.mono (locally_uniform_pair_iff.mp (DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.funSplitAt a Γ) :
      IsLocallyUniform (commonRefinement (E a) fun ω (b : {b // b ≠ a}) ↦ E b ω))).2.2 (fun _ _ hω ↦ hω)
    fun _ _ hω ↦ funext fun t ↦ congrFun hω ⟨i t, hi t⟩

theorem exists_jointly_uniform_prime_digits (p : ℕ) [Fact p.Prime] σ [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → DigitSampleSpace → ZMod p, IsLocallyUniform fun ω α ↦ E α ω :=
  ⟨_, uniform_of_distinct_digit_coordinates (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

end IsLocallyUniform

/-- Flat representatives add pointwise to represent the finite convolution of their filtrations. -/
theorem rep_finset_sum_of_rep_box {L : Type} [NormalizedCompleteValuedLattice L] {Ω} [MeasurableSpace Ω] {ν}
    {Φ : ValuedFiltration.Flat L ν} {σ} s {X : σ → Ω → ℝ} {x : σ → ValuedFiltration L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω ↦ ∑ α ∈ s, X α ω) (finsetBoxFold s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω ↦ (l.map fun α ↦ X α ω).sum)
      (List.foldr (fun u v ↦ box u v) 0 (l.map x)) := fun l ↦ by
    induction l with
    | nil => simpa using Φ.inducedConstruction
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [finsetBoxFold, Finset.sum_toList] using key s.toList

open ValuedFiltration RankedSubspaceSystem in
theorem step_pairing_map_rank_preserving {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ S : M.Sub Unit, subspaceRank (M := N) (φ.app Unit S) = subspaceRank S) x y a :
    tailSecondMoment (mapFiltration φ hφ x) (mapFiltration φ hφ y) a = tailSecondMoment x y a := by
  unfold tailSecondMoment mapFiltration
  rw [joint_slope_measure_map_of_inf _ _ _ φ.subspace_hom_app_inf]

section Model

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

open FilteredSubspaceSystem in
theorem IsFixedOverVariable.fixed_step_inf_sup_indicators {Z : DigitSampleSpace → Γ} {y z : W.M.F} (hy : IsFixedOverVariable Z y) (hz : IsFixedOverVariable Z z) a b :
    IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a ⊓ z.step b) : W.M.F) ∧
      IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a ⊔ z.step b) : W.M.F) := by
  have H {x : W.M.F} (hx : IsFixedOverVariable Z x) g (hg : renameDigits g Z = Z) c : (W.act.hom g).app Unit (x.step c) = x.step c := by
    rw [← filtration_action_step, ← smul_eq_act_on_filtration, hx g hg]
  constructor <;> intro g hg <;>
  · rw [smul_eq_act_on_filtration]
    unfold actOnFiltration RankedSubspaceSystem.mapFiltration
    rw [ValuedFiltration.map_valuation_preserving_unit_step]
    simp only [OrderHom.coe_mk, SubspaceSystem.Hom.subspace_hom_app_inf, SubspaceSystem.Hom.subspace_hom_app_sup, H hy g hg, H hz g hg]

open IndexedPartitionFiltration ConstraintTerm in
/-- An independent partition and a fixed filtration have step intersection rank equal to the product of their individual step ranks. -/
theorem rank_partition_step_inf_of_indep [W.IsDense] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : IsFixedOverVariable Z y) a b :
    val ((kernelPartitionFiltration W E).step a ⊓ y.step b) = val ((kernelPartitionFiltration W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.exists_lift_of_slice_tuple_mem_up h
  have hY : IsFinitelySupportedSubspace (Setoid.ker (renameDigits B.g⁻¹ E)) B.I := by
    unfold IsFinitelySupportedSubspace
    rwa [← partition_move_le_iff (B.g : Equiv.Perm DigitSampleSpace), ← ker_rename_digits, DigitProbabilityLemmas.rename_digits_mul_inv_cancel]
  have hF : B.g⁻¹ • kernelPartitionFiltration W E = kernelPartitionFiltration W (renameDigits B.g⁻¹ E) := smul_partitionFiltration B.g⁻¹ h.1
  have hP : ∀ (x : W.M.F) (c : ℝ), (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ ↦ rfl
  have key := unitStep (ι := Unit) (⟨F (Setoid.ker (renameDigits B.g⁻¹ E)), a, ⟨B.I, isSupported_stepFiltration hY⟩, isSupported_stepFiltration hY, rfl⟩ :
    (kernelPartitionFiltration W (renameDigits B.g⁻¹ E)).step a ∈ supportedStepSet HasFiniteFiltrationSupport W.F B.I) (hy.complCoordPartition hoff b)
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at key
  calc val ((kernelPartitionFiltration W E).step a ⊓ y.step b)
      = RankedSubspaceSystem.subspaceRank ((B.g⁻¹ • y).step b ⊓ (kernelPartitionFiltration W (renameDigits B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← hP, ← hP, ← SubspaceSystem.Hom.subspace_hom_app_inf, W.subspace_action_preserves_rank]
        rfl
    _ = _ := by
        rw [key, ← hF, ← hP, ← hP, W.subspace_action_preserves_rank, W.subspace_action_preserves_rank]
        exact mul_comm _ _

end Model

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

namespace SingleDigitFiltrationSystem

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod p} {e : DigitSampleSpace → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem isFiniteMeasure_digit_system : IsFiniteMeasure D.m := (digit_measure_finite_support_mass D).1

theorem measure_compl_digit_interval : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (digit_measure_finite_support_mass D).2.1

theorem single_digit_congr_on_prime_interval (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (he : IsLocallyUniform e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.specialFiberSingleDigitFiltration γ e = D.specialFiberSingleDigitFiltration γ' e :=
  congr D hγ hγ' he (ae_iff.2 (measure_mono_null (fun μ hμ hmem ↦ hμ (h μ hmem)) D.measure_compl_digit_interval))

open Real in
theorem single_digit_comp_prime_power_scale (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √q) e = D.specialFiberSingleDigitFiltration γ e := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [hq, Nat.cast_pow, pow_mul', sqrt_sq (by positivity)]
  refine D.single_digit_congr_on_prime_interval (DigitReplication.isDigitWeight_comp_scale_mod_prime hγ (by positivity)) hγ he fun μ h ↦ congrArg γ ?_
  have hμ := one_pos.trans_le h.1
  have h1 : logb p μ < 1 := by rw [logb_lt_iff_lt_rpow hp hμ, rpow_one]; exact h.2
  have hfl : ⌊logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [logb_mul (by positivity) hμ.ne', logb_pow, logb_self_eq_one hp, mul_one,
      Int.floor_eq_iff]; push_cast; constructor <;> linarith [logb_nonneg hp h.1]
  rw [scaleModPrimePower, hfl, zpow_natCast, mul_div_cancel_left₀ _ (by positivity)]

open DigitReplication in
theorem dist_sq_eq_slope_difference_moment (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (he : IsLocallyUniform e) :
    dist (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.isFiniteMeasure_digit_system
  have h1 := integrable_slope_product D.measure_compl_digit_interval hγ hγ
  have h2 := integrable_slope_product D.measure_compl_digit_interval hγ' hγ'
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, cone_pairing_eq_joint_moment D hγ hγ he,
    cone_pairing_eq_joint_moment D hγ' hγ' he, cone_pairing_eq_joint_moment D hγ hγ' he, ← integral_add h1 h2,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact h1.add h2
  · exact (integrable_slope_product D.measure_compl_digit_interval hγ hγ').const_mul 2

/-- This convolves the weighted single-digit filtrations over the finite index family. -/
def digitBoxSum (γ : σ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod p) :=
  finsetBoxFold Finset.univ fun α ↦ D.specialFiberSingleDigitFiltration (γ α) (E α)

theorem single_digit_fixed_by_stabilizer (hγ : IsDigitWeight p γ) (hE : IsLocallyUniform fun ω α ↦ E α ω) α :
    IsFixedOverVariable (fun ω α ↦ E α ω) (D.specialFiberSingleDigitFiltration γ (E α)) :=
  ((D.eqv γ hγ).idempotent_fixes_image (hE.trivialObject α)).mono fun _ _ hω ↦ congrFun hω α

theorem digitBoxSum_fixed_by_joint_stabilizer {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    IsFixedOverVariable (fun ω α ↦ E α ω) (D.digitBoxSum γ E) := fun g hg ↦ by
  unfold digitBoxSum; rw [smul_finset_box_fold]
  exact congrArg _ (funext fun α ↦ D.single_digit_fixed_by_stabilizer (hγ α) hE α g hg)

open IsLocallyUniform in
theorem single_digit_pairing_away_coord_zero (hγ : IsDigitWeight p γ) (hE : IsLocallyUniform fun ω α ↦ E α ω) {a} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y} (hy : IsFixedOverVariable (fun ω t ↦ E (i t) ω) y) :
    conePairing (D.specialFiberSingleDigitFiltration γ (E a)) y = 0 :=
  pairing_eq_zero_of_indep (indep_uniform_coord_of_excluded_index hE hi) ((is_equivariant_replication_family D hγ).replication_bound _ (trivialObject hE a))
    ((D.eqv γ hγ).idempotent_fixes_image (trivialObject hE a)) hy

theorem exists_flat_representation (hE : IsLocallyUniform fun ω α ↦ E α ω) {J} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, IsDigitWeight p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω ↦ ω j) (D.specialFiberSingleDigitFiltration (γ j) (E (a j))) := by
  obtain ⟨E', hE'⟩ := exists_jointly_uniform_prime_digits p ((_ : σ) × Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := finitePower D (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) hE hE'
  obtain ⟨ν, hν, Φ, hΦ⟩ := ValuedFiltration.IsCompatibleOppositeFamily.exists_flat_representation
    (x := fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x (a j, ⟨γ j, hγ j⟩)))
    (x' := fun j ↦ RankedSubspaceSystem.mapFiltration φ hφ (x' (a j, ⟨γ j, hγ j⟩)))
    ⟨fun _ ↦ RankedSubspaceSystem.opposite_map_filtration φ hφ (hc.1 _), fun _ _ ↦
      ⟨RankedSubspaceSystem.isometric_hom_preserves_convolution φ hφ (hc.1 _) (hc.2 _ _).1,
        RankedSubspaceSystem.isometric_hom_preserves_convolution φ hφ (hc.1 _) (hc.2 _ _).2⟩⟩
  exact ⟨ν, hν, Φ, fun j ↦ (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem single_digit_pairing_nonneg_of_fixed {γ} {e} (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e)
    {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) {u} (hu : IsFixedOverVariable Z u) : 0 ≤ conePairing u (D.specialFiberSingleDigitFiltration γ e) := by
  rw [cone_pairing_comm]
  exact pairing_invariant_nonneg_of_self_le (is_equivariant_replication_family D hγ) (le D hγ hγ fun _ _ ↦ le_rfl) he
    (hu.fixed_over_finite_digits_of_local integerNodeProjectiveConv)

private theorem fixed_step_indicator_of_fixed {Δ : Type} {Z : DigitSampleSpace → Δ} {y : W.M.F} (hy : IsFixedOverVariable Z y) a :
    IsFixedOverVariable Z (ValuedFiltration.unitStep (y.step a) : W.M.F) := by
  simpa using (hy.fixed_step_inf_sup_indicators hy a a).1

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν}

theorem integral_mul_joint_test_eq_zero (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    {y z : W.M.F} (hLeftFiltrationGenerated : IsFixedOverVariable Z y) (hRightFiltrationGenerated : IsFixedOverVariable Z z) (hDigitOrthogonalToFirst : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0)
    (spectralPairPlaces : conePairing (D.specialFiberSingleDigitFiltration γ e) z = 0) {f g h : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) (ry : Φ.Rep g y)
    (hSecondFlatRepresentative : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω ↦ f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := hLeftFiltrationGenerated.fixed_step_inf_sup_indicators hRightFiltrationGenerated
  have H {y : W.M.F} (hy : IsFixedOverVariable Z y) (h0 : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0) :=
    ValuedFiltration.step_pairing_eq_zero_of_nonneg ((is_equivariant_replication_family D hγ).replication_bound e he).slopeMoment
      (fun b ↦ single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (fixed_step_indicator_of_fixed hy b))
      (by rwa [cone_pairing_comm])
  exact ValuedFiltration.Flat.integral_mul_joint_test_eq_zero hDigitFlatRepresentative ry hSecondFlatRepresentative
    (fun a b ↦ single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (hfix a b).1)
    (fun a b ↦ single_digit_pairing_nonneg_of_fixed D hγ he integerNodeProjectiveConv (hfix a b).2)
    (H hLeftFiltrationGenerated hDigitOrthogonalToFirst) (H hRightFiltrationGenerated spectralPairPlaces) hF int

open ValuedFiltration in
theorem tail_energy_box_eq_add_of_cross_zero (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    {y z} (hLeftFiltrationGenerated : IsFixedOverVariable Z y) (hRightFiltrationGenerated : IsFixedOverVariable Z z) (hDigitOrthogonalToFirst : conePairing (D.specialFiberSingleDigitFiltration γ e) y = 0)
    (spectralPairPlaces : conePairing (D.specialFiberSingleDigitFiltration γ e) z = 0) {f g h : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) (ry : Φ.Rep g y)
    (hSecondFlatRepresentative : Φ.Rep h z) a :
    tailSecondMoment (D.specialFiberSingleDigitFiltration γ e ⊞₂ y) z a = tailSecondMoment (D.specialFiberSingleDigitFiltration γ e) z a + tailSecondMoment y z a := by
  refine Flat.tail_energy_box_eq_add_of_cross_zero hDigitFlatRepresentative ry hSecondFlatRepresentative a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.profile_measurable hSecondFlatRepresentative measurableSet_Ici
  have hFunctionEquality : (h ⁻¹' Set.Ici a).indicator (fun ω ↦ f ω * g ω) =
      fun ω ↦ f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, hFunctionEquality]
  exact D.integral_mul_joint_test_eq_zero hγ he integerNodeProjectiveConv hLeftFiltrationGenerated hRightFiltrationGenerated hDigitOrthogonalToFirst spectralPairPlaces hDigitFlatRepresentative ry hSecondFlatRepresentative
    (F := fun q ↦ if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (hFunctionEquality ▸ ((Φ.memLp hDigitFlatRepresentative).integrable_mul (Φ.memLp ry)).indicator hA)

open ValuedFiltration in
omit [IsFiniteMeasure ν] in
theorem rep_single_digit_has_all_moments (hγ : IsDigitWeight p γ) (he : IsLocallyUniform e) {f : Ω → ℝ} (hDigitFlatRepresentative : Φ.Rep f (D.specialFiberSingleDigitFiltration γ e)) :
    HasAllAbsoluteMoments ν f := by
  refine ⟨Φ.profile_measurable hDigitFlatRepresentative, fun n ↦ (Flat.integrable_coord_mul_quantileMeasure hDigitFlatRepresentative (F := fun t ↦ |t| ^ n)
    (by fun_prop)).1 ?_⟩
  obtain ⟨ρ, hle⟩ := hγ.2
  have hγ' : IsDigitWeight p (fun μ ↦ ρ - γ μ) := (IsDigitWeight.const ρ).subtractProfiles hγ.1
  have hCoordIdentity := integral_slope_excess_le_box_of_pairing
    (fun a ↦ single_digit_pairing_nonneg_of_fixed D hγ' he he.1 (fixed_step_indicator_of_fixed (fun g hg ↦ by rw [D.eqv γ hγ g e he, hg]) a))
  rw [← add D hγ hγ' he, D.single_digit_congr_on_prime_interval (hγ.add hγ') (SpecialFiberModel.isDigitWeight_one.smul ρ) he
      (fun μ hμ ↦ by simp [add_tsub_cancel_of_le (hle ⟨μ, hμ, rfl⟩)]), smul D SpecialFiberModel.isDigitWeight_one he, D.one e he] at hCoordIdentity
  have hMeasureSliceBounds := law_partitionFiltration_gaussian (W := W) he.1
  have hFiltrationLawMass : ∀ x : W.M.F, IsProbabilityMeasure x.slopeMeasure := fun x ↦
    isProbabilityMeasure_iff_real.2 (by rw [slope_measure_real_univ, ← slope_measure_real_univ (kernelPartitionFiltration W e), hMeasureSliceBounds]; simp)
  refine integrable_abs_pow_of_stop_loss_order ?_ ?_ ?_ hCoordIdentity n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (integrable_fst_joint_slope_measure _ _)
  · intro s
    rw [law_smul_eq_map, hMeasureSliceBounds, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · exact ((is_equivariant_replication_family D hγ).replication_bound e he).slopeMoment.trans
      (IsNonpositiveOnFixedPoints.smul (partitionFiltration_replication_bound he.1) ρ).slopeMoment.symm

variable {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, IsDigitWeight p (β α))
  {E : Option σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω o ↦ E o ω) (a : ℝ)

/-- This is the step pairing of the distinguished weighted digit with the convolution of the remaining weighted digits. -/
def digitStepPairing (β : σ → ℝ → ℝ≥0) (E : Option σ → DigitSampleSpace → ZMod p) (a : ℝ) γ :=
  ValuedFiltration.tailSecondMoment (D.specialFiberSingleDigitFiltration γ (E none)) (D.digitBoxSum β fun α ↦ E (some α)) a

private lemma isDigitWeight_indicator_one {I} (hI : MeasurableSet I) : IsDigitWeight p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma norm_sq_single_digit_indicator {e} (he : IsLocallyUniform e) {I} (hI : MeasurableSet I) :
    radialNorm (D.specialFiberSingleDigitFiltration (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← cone_pairing_self, cone_pairing_eq_joint_moment D (isDigitWeight_indicator_one hI)
    (isDigitWeight_indicator_one hI) he, ← integral_indicator_one hI]
  congr 1; funext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

include hβ hE

theorem step_pairing_invariant_uniform_family (hγ : IsDigitWeight p γ) {E' : Option σ → DigitSampleSpace → ZMod p} (hPointwiseCompatibility : IsLocallyUniform fun ω o ↦ E' o ω) :
    D.digitStepPairing β E a γ = D.digitStepPairing β E' a γ := by
  obtain ⟨g, hg⟩ := conj' hE.1 hPointwiseCompatibility.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hE hPointwiseCompatibility)
  obtain rfl : (fun o ↦ renameDigits g (E o)) = E' := funext fun o ↦ funext fun ω ↦ congrFun (congrFun hg ω) o
  refine (step_pairing_map_rank_preserving (W.act.hom g) (W.subspace_action_preserves_rank g Unit) _ _ a).symm.trans ?_
  unfold digitStepPairing digitBoxSum
  congr 1
  · exact D.eqv γ hγ g _ (hE.trivialObject none)
  · exact (smul_finset_box_fold ..).trans (congrArg _ (funext fun α ↦ D.eqv (β α) (hβ α) g _ (hE.trivialObject (some α))))

theorem digit_step_pairing_smul_sq (hγ : IsDigitWeight p γ) (c : ℝ≥0) : D.digitStepPairing β E a (c • γ) = c ^ 2 * D.digitStepPairing β E a γ := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE (J := Option σ) (fun j ↦ j.elim none some) (fun j ↦ j.elim γ β)
    (by rintro (_ | α); exacts [hγ, hβ α])
  unfold digitStepPairing
  rw [smul D hγ (hE.trivialObject none)]
  exact ValuedFiltration.Flat.tail_energy_smul_eq_sq_mul (hΦ none) (rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some α)) c a

/-- The square root of the step pairing varies by at most the distance between the corresponding digit filtrations. -/
theorem abs_sqrt_step_pairing_sub_le (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    |√(D.digitStepPairing β E a γ) - √(D.digitStepPairing β E a γ')| ≤ dist (D.specialFiberSingleDigitFiltration γ (E none)) (D.specialFiberSingleDigitFiltration γ' (E none)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE (J := Option (Option σ)) (fun j ↦ j.elim none id)
    (fun j ↦ j.elim γ' fun o ↦ o.elim γ β) (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ValuedFiltration.Flat.abs_sqrt_tail_energy_sub_le_dist (hΦ (some none)) (hΦ none) (rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some (some α))) a

/-- For disjoint weights, the step pairing of their sum is the sum of their step pairings. -/
theorem step_pairing_add_of_disjoint_weights (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.digitStepPairing β E a (γ + γ') = D.digitStepPairing β E a γ + D.digitStepPairing β E a γ' := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE (J := Option (Option σ)) (fun j ↦ j.elim none id)
    (fun j ↦ j.elim γ' fun o ↦ o.elim γ β) (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  have he := hE.trivialObject none
  have hz := digitBoxSum_fixed_by_joint_stabilizer D hβ (hE.of_reindexing (Option.some_injective σ))
  unfold digitStepPairing
  rw [add D hγ hγ' he]
  exact tail_energy_box_eq_add_of_cross_zero D hγ he hE.1 (single_digit_fixed_by_stabilizer D hγ' hE none)
    (hz.mono fun _ _ hω ↦ funext fun α ↦ congrFun hω (some α))
    (by simp [cone_pairing_eq_joint_moment D hγ hγ' he, ← NNReal.coe_mul, h])
    (single_digit_pairing_away_coord_zero D hγ hE (i := some) Option.some_ne_none hz) (hΦ (some none)) (hΦ none) (rep_finset_sum_of_rep_box Finset.univ fun α ↦ hΦ (some (some α))) a

theorem step_pairing_one_eq_rank_mul_log : D.digitStepPairing β E a 1 = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * Real.log p := by
  have he := hE.trivialObject none
  unfold digitStepPairing
  rw [D.one _ he, ValuedFiltration.tail_second_moment_of_indep (rank_partition_step_inf_of_indep
    (hE.indep_uniform_coord_of_excluded_index (i := some) Option.some_ne_none)
    (digitBoxSum_fixed_by_joint_stabilizer D hβ (hE.of_reindexing (Option.some_injective σ)))) a,
    norm_sq_partitionFiltration he.1, he.H, ZMod.card]

open Finset ValuedFiltration IsLocallyUniform Sigma Option RankedSubspaceSystem NNReal in
theorem step_pairing_comp_sqrt_two_scale (hγ : IsDigitWeight p γ) : D.digitStepPairing β E a (γ ∘ scaleModPrimePower p √2) = D.digitStepPairing β E a γ := by
  let q : Option σ → ℕ := fun o ↦ o.elim 2 fun _ ↦ 1
  obtain ⟨E', hE'⟩ := exists_jointly_uniform_prime_digits p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := finitePower D q (by rintro (_ | _) <;> simp [q]) hE hE'
  have hw := DigitReplication.isDigitWeight_comp_scale_mod_prime hγ (c := √2) (by positivity)
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o ↦ ⟨o, o.rec l fun _ ↦ ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := fun _ _ _ h ↦ congrArg fst h
  let b l := D.specialFiberSingleDigitFiltration (γ ∘ scaleModPrimePower p √2) (E' (i l none))
  let y := D.digitBoxSum β fun α ↦ E' (i 0 (some α))
  obtain ⟨ν, hν, Φ, hΦ⟩ := exists_flat_representation D hE' (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l ↦ i l none) fun α ↦ i 0 (some α)) (Sum.elim (fun _ ↦ _) β)
    (by rintro (_ | α); exacts [hw, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω ↦ ω (.inl l)) (b l) := fun l ↦ hΦ (.inl l)
  have hy : Φ.Rep (fun ω ↦ ∑ α, ω (.inr α)) y := rep_finset_sum_of_rep_box univ fun α ↦ hΦ (.inr α)
  have hz : IsFixedOverVariable (fun ω α ↦ E' (i 0 (some α)) ω) y :=
    digitBoxSum_fixed_by_joint_stabilizer D hβ (of_reindexing hE' fun _ _ h ↦ some.inj (hi 0 h))
  have hsplit : tailSecondMoment (b 0 ⊞₂ b 1) y a = tailSecondMoment (b 0) y a + tailSecondMoment (b 1) y a :=
    tail_energy_box_eq_add_of_cross_zero D hw (trivialObject hE' _) hE'.1
      (single_digit_fixed_by_stabilizer D hw hE' _) (hz.mono fun _ _ h ↦ funext fun _ ↦ congrFun h _)
      (single_digit_pairing_away_coord_zero D hw hE' (i := fun _ : Unit ↦ i 1 none)
        (fun _ h ↦ absurd (congrArg (·.2.val) h) (by simp [i])) (single_digit_fixed_by_stabilizer D hw (of_reindexing hE' fun _ _ _ ↦ rfl) ()))
      (single_digit_pairing_away_coord_zero D hw hE' (fun _ h ↦ by have := congrArg fst h; simp [i] at this) hz) (hb 0) (hb 1) hy a
  have hconj : ∀ l, tailSecondMoment (b l) y a = D.digitStepPairing β E a (γ ∘ scaleModPrimePower p √2) :=
    fun l ↦ step_pairing_invariant_uniform_family D hβ (of_reindexing hE' (hi l)) a hw hE
  have hX : mapFiltration ψ hψ (x (none, ⟨γ, hγ⟩)) = (sqrt 2)⁻¹ • (b 0 ⊞₂ b 1) :=
    fin_two_filtration_convolution b ▸ (hx none ⟨γ, hγ⟩).2
  have hR : mapFiltration ψ hψ (finsetBoxFold univ fun α ↦ x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [DigitReplication.map_filtration_finset_box]
    refine congrArg _ (funext fun α ↦ ?_)
    rw [(hx (some α) ⟨β α, hβ α⟩).2, show sqrt (q (some α)) = 1 by simp [q], inv_one, one_smul,
      show (univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} from
      eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩, finset_box_fold_singleton]
    exact single_digit_comp_prime_power_scale D (hβ α) (trivialObject hE' _) (n := 0) (by simp [q])
  have hrx : (D.digitBoxSum β fun α ↦ E (some α)) = mapFiltration φ hφ (finsetBoxFold univ fun α ↦ x (some α, ⟨β α, hβ α⟩)) := by
    simp only [DigitReplication.map_filtration_finset_box, hx]; rfl
  show _ = tailSecondMoment _ _ a
  rw [(hx none ⟨γ, hγ⟩).1.symm, hrx, step_pairing_map_rank_preserving, ← step_pairing_map_rank_preserving ψ hψ, hX, hR,
    Flat.tail_energy_smul_eq_sq_mul (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj, ← NNReal.coe_pow, inv_pow, NNReal.sq_sqrt]
  push_cast
  ring

open Real in
/-- For primes at least three, the distinguished digit's step pairing equals its squared norm times the step rank of the remaining convolution. -/
theorem step_pairing_eq_rank_mul_norm_sq (hp : 3 ≤ p) (hγ : IsDigitWeight p γ) :
    D.digitStepPairing β E a γ = val ((D.digitBoxSum β fun α ↦ E (some α)).step a) * radialNorm (D.specialFiberSingleDigitFiltration γ (E none)) ^ 2 := open Set ValuedFiltration in by
  have he := IsLocallyUniform.trivialObject hE none
  have := isFiniteMeasure_digit_system D
  have h1 := step_pairing_one_eq_rank_mul_log D hβ hE a
  set s := val ((D.digitBoxSum β fun α ↦ E (some α)).step a)
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left (by rw [← h1]; exact tail_second_moment_nonneg _ _ _) (log_pos (by exact_mod_cast (by omega : 1 < p)))
  have hI : ∀ I, MeasurableSet I → D.digitStepPairing β E a (I.indicator 1) = s * D.m.real I := by
    intro I hI
    obtain ⟨ν, hν, hνq⟩ := exists_measure_of_dominated_additive D.m (fun J ↦ D.digitStepPairing β E a (J.indicator 1))
      (fun _ _ ↦ tail_second_moment_nonneg _ _ _)
      (fun _ hJ ↦ (tail_second_moment_le_norm_sq _ _ _).trans (norm_sq_single_digit_indicator D he hJ).le)
      (fun J J' hJ hJ' hd ↦ by
        rw [indicator_union_of_disjoint hd]
        exact step_pairing_add_of_disjoint_weights D hβ hE a (isDigitWeight_indicator_one hJ) (isDigitWeight_indicator_one hJ') fun μ ↦ by
          by_cases hμ : μ ∈ J <;> simp [hμ, disjoint_left.1 hd])
    have huniv : ν.real univ = s * log p := by rw [hνq _ .univ, indicator_univ, h1]
    rw [← hνq I hI, digit_measure_eq_logDigitMeasure D hp]
    rcases hs.eq_or_lt with h0 | hs
    · rw [← h0, zero_mul] at huniv ⊢
      exact le_antisymm (huniv ▸ measureReal_mono (subset_univ I)) measureReal_nonneg
    have hK : MeasurableSet (Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hsupp : ν (Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm (by
      simpa [measureReal_def, measure_compl_digit_interval D] using (hνq _ hK).trans_le ((tail_second_moment_le_norm_sq _ _ _).trans (norm_sq_single_digit_indicator D he hK).le)) measureReal_nonneg)
    have hinv : ν.map (scaleModPrimePower p √2) = ν := Measure.ext fun J hJ ↦ by
      rw [Measure.map_apply (DigitReplication.measurable_scale_mod_prime _) hJ, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ν _)]
      exact (hνq _ (DigitReplication.measurable_scale_mod_prime _ hJ)).trans ((step_pairing_comp_sqrt_two_scale D hβ hE a (isDigitWeight_indicator_one hJ)).trans (hνq _ hJ).symm)
    rw [← measure_eq_log_of_sqrt_two_invariant hp ((toNNReal s)⁻¹ • ν) (by simp [hsupp]) (by simp [hs.le, huniv, hs.ne'])
      (by rw [Measure.map_smul, hinv]; exact (DigitReplication.measurable_scale_mod_prime _).aemeasurable)]
    simp [hs.le, hs.ne']
  have hS : ∀ f : SimpleFunc ℝ NNReal, D.digitStepPairing β E a f = s * radialNorm (D.specialFiberSingleDigitFiltration f (E none)) ^ 2 := by
    refine SimpleFunc.induction (fun c {I} hI' ↦ ?_) (fun f g hdis hf hg ↦ ?_)
    · have hpc : ⇑(SimpleFunc.piecewise I hI' (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
        funext μ
        by_cases hμ : μ ∈ I <;> simp [hμ]
      rw [hpc, digit_step_pairing_smul_sq D hβ hE a (isDigitWeight_indicator_one hI') c, hI I hI',
        smul D (isDigitWeight_indicator_one hI') he, radial_norm_smul, mul_pow, norm_sq_single_digit_indicator D he hI']
      ring
    · have hfg : ∀ μ, f μ * g μ = 0 := fun μ ↦ Classical.byContradiction fun h ↦
        disjoint_left.1 hdis (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
      have hip : conePairing (D.specialFiberSingleDigitFiltration f (E none)) (D.specialFiberSingleDigitFiltration g (E none)) = 0 := by
        rw [cone_pairing_eq_joint_moment D (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) he]
        simp [← NNReal.coe_mul, hfg]
      rw [SimpleFunc.coe_add, step_pairing_add_of_disjoint_weights D hβ hE a (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) hfg,
        hf, hg, add D (isDigitWeight_simpleFunc f) (isDigitWeight_simpleFunc g) he, radial_norm_sq_box, hip]
      ring
  obtain ⟨f, hf⟩ := IsDigitWeight.exists_simpleFunc_weight_L2_approx hγ (measure_compl_digit_interval D)
  set b := D.specialFiberSingleDigitFiltration γ (E none)
  have hd : Tendsto (fun n ↦ dist (D.specialFiberSingleDigitFiltration (f n) (E none)) b) atTop (𝓝 0) := by
    refine (sqrt_zero ▸ (continuous_sqrt.tendsto 0).comp hf).congr fun n ↦ ?_
    rw [Function.comp_apply, ← dist_sq_eq_slope_difference_moment D (isDigitWeight_simpleFunc (f n)) hγ he, sqrt_sq dist_nonneg]
  have hu : Tendsto (fun n ↦ √(D.digitStepPairing β E a (f n))) atTop (𝓝 √(D.digitStepPairing β E a γ)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ abs_sqrt_step_pairing_sub_le D hβ hE a (isDigitWeight_simpleFunc (f n)) hγ) hd)
  have hv : Tendsto (fun n ↦ √(D.digitStepPairing β E a (f n))) atTop (𝓝 (√s * radialNorm b)) :=
    (((tendsto_iff_dist_tendsto_zero.2 hd).dist tendsto_const_nhds).const_mul √s).congr fun n ↦ by
      rw [hS, sqrt_mul hs, sqrt_sq (radial_norm_nonneg _)]; rfl
  have h0 : 0 ≤ D.digitStepPairing β E a γ := tail_second_moment_nonneg _ _ _
  rw [← sq_sqrt h0, tendsto_nhds_unique hu hv, mul_pow, sq_sqrt hs]

end SingleDigitFiltrationSystem

namespace SingleDigitFiltrationSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsDigitWeight p (γ α))
  {E : σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α ↦ E α ω)
include hγ hE

open Finset ValuedFiltration in
/-- The next even moment of a represented digit sum is controlled by the preceding moment times the second moment plus a sum of high individual moments. -/
private theorem even_moment_sum_recursion_with_error {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {Φ : ValuedFiltration.Flat (W.M.Sub Unit) ν} {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.specialFiberSingleDigitFiltration (γ α) (E α)))
    (hp : 3 ≤ p) {δ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∫ ω, (∑ i, X i ω) ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) := by
  have hX j := D.rep_single_digit_has_all_moments (hγ j) (hE.trivialObject j) (rep j)
  have hU := HasAllAbsoluteMoments.joinVal univ fun j _ ↦ hX j
  have r j : Φ.Rep (fun ω ↦ ∑ i, X i ω - X j ω) (D.digitBoxSum (fun i : {i // i ≠ j} ↦ γ i) fun i ↦ E i) := by
    convert rep_finset_sum_of_rep_box univ fun i : {i // i ≠ j} ↦ rep i with ω
    rw [← sum_erase_eq_sub (mem_univ j)]
    exact sum_subtype _ (by simp) _
    rfl
  have L j n : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
    have hR := hE.of_reindexing (τ := {i // i ≠ j}) Subtype.val_injective
    have hz := D.digitBoxSum_fixed_by_joint_stabilizer (fun i : {i // i ≠ j} ↦ hγ i) hR
    have h0 := D.single_digit_pairing_away_coord_zero (hγ j) hE (i := Subtype.val) (·.2) hz
    exact D.integral_mul_joint_test_eq_zero (hγ j) (hE.trivialObject j) hR.1 hz hz h0 h0 (rep j) (r j) (r j)
      (F := (·.1 ^ n)) (by fun_prop) ((hX j).mul ((hU.subtractProfiles (hX j)).pow n)).integrable_of_moment_or_weight
  convert even_sum_moment_le_variance_bound hX (fun j ↦ by positivity) hδ m L fun j ↦ Flat.integral_sq_mul_eq_mul_integral (rep j) (r j)
    (fun a ↦ D.step_pairing_eq_rank_mul_norm_sq (fun i : {i // i ≠ j} ↦ hγ i) (hE.of_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ (2 * m))) (by fun_prop) (((hX j).pow 2).mul ((hU.subtractProfiles (hX j)).pow _)).integrable_of_moment_or_weight
    ((hU.subtractProfiles (hX j)).pow _).integrable_of_moment_or_weight using 5
  simp only [Equiv.optionSubtypeNe_none, Flat.radial_norm_sq_eq_weighted_rank_sum (rep _), sq, sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ ((hX j).mul hU).integrable_of_moment_or_weight]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sub_eq_zero, ← integral_sub ((hX j).mul hU).integrable_of_moment_or_weight ((hX j).mul (hX j)).integrable_of_moment_or_weight]
  simpa [mul_sub] using L j 1

open Finset ValuedFiltration in
/-- The next even moment of a digit convolution is bounded by the current even moment times its squared norm and the Gaussian recursion factor. -/
theorem digit_box_even_moment_recursion (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.digitBoxSum γ E).slopeMeasure ≤
    (2 * m + 1) * (radialNorm (D.digitBoxSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.digitBoxSum γ E).slopeMeasure) := by
  refine ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ ↦ (2 * m + 1) * ((1 + t) ^ (2 * m) *
    (radialNorm (D.digitBoxSum γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.digitBoxSum γ E).slopeMeasure) + (t ^ 2 + t) ^ (2 * m) *
      ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.specialFiberSingleDigitFiltration (γ α) (E α)).slopeMeasure)).tendsto 0).comp
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt)))) (fun N ↦ ?_)
    |>.trans_eq (by simp [hm])
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  generalize hq : ((p ^ N) ^ 2) ^ 2 = q
  obtain ⟨E', hE'⟩ := exists_jointly_uniform_prime_digits p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.finitePower (fun _ ↦ q) (fun _ ↦ hq ▸ by positivity) hE hE'
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have hqR : (q : ℝ) = (((p : ℝ) ^ N) ^ 2) ^ 2 := by simp [← hq]
  have hcR : (c : ℝ) = (((p : ℝ) ^ N) ^ 2)⁻¹ := by simp [← hc, ← hq]
  have law := (RankedSubspaceSystem.map_filtration_slope_measure φ hφ (finsetBoxFold univ fun α ↦ x (α, ⟨γ α, hγ α⟩))).trans
    (RankedSubspaceSystem.map_filtration_slope_measure ψ hψ _).symm
  simp only [DigitReplication.map_filtration_finset_box, hx, hc,
    D.single_digit_comp_prime_power_scale (hγ _) (hE'.trivialObject _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hE' (·) (fun j ↦ γ j.1) fun j ↦ hγ j.1
  have J k : ∫ s, s ^ k ∂(D.digitBoxSum γ E).slopeMeasure = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := by
    rw [digitBoxSum, law, Flat.integral_prod_measure_eq_quantile
      (rep_finset_sum_of_rep_box _ fun α ↦ Φ.smul c (rep_finset_sum_of_rep_box _ fun l ↦ rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, mul_sum]
  have B j k : ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.specialFiberSingleDigitFiltration (γ j.1) (E j.1)).slopeMeasure := by
    obtain ⟨g, hg⟩ := conj' (hE.trivialObject j.1).1 (hE'.trivialObject j).1
      fun c ↦ ((hE.trivialObject j.1).2 c).trans ((hE'.trivialObject j).2 c).symm
    rw [← (law_mean_invariant_under_action g _).1, D.eqv (γ j.1) (hγ j.1) g _ (hE.trivialObject j.1), hg,
      Flat.integral_prod_measure_eq_quantile (rep j) (F := (· ^ k)) (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.even_moment_sum_recursion_with_error (X := fun j (ω : _ → ℝ) ↦ c * ω j) (fun j ↦ (hγ j.1).smul c) hE'
    (fun j ↦ by rw [D.smul (hγ j.1) (hE'.trivialObject j) c]; exact Φ.smul c (rep j)) hp (inv_pos.2 u0) m
  simp only [B, J, Function.comp_apply, radial_norm_sq_eq_slope_second_moment, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul, ← mul_sum] at key ⊢
  refine key.trans_eq ?_
  congr 2
  rw [hcR, hqR]
  generalize (p : ℝ) ^ N = u at u0 ⊢
  rw [pow_add, show u⁻¹ ^ 2 + u⁻¹ = (1 + u⁻¹⁻¹) * (u ^ 2)⁻¹ by field_simp, mul_pow]
  field_simp

/-- For primes at least three, every admissibly weighted jointly uniform digit convolution satisfies the Gaussian even moment bounds. -/
theorem digitBoxSum_has_gaussian_moment_bounds (hp : 3 ≤ p) : HasGaussianEvenMomentBounds (D.digitBoxSum γ E) := fun k ↦ ⟨by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_representation hE (·) γ hγ
  exact (ValuedFiltration.Flat.integrable_coord_mul_quantileMeasure (rep_finset_sum_of_rep_box _ rep) (by fun_prop)).2
    ((HasAllAbsoluteMoments.joinVal _ fun i _ ↦ D.rep_single_digit_has_all_moments (hγ i) (hE.trivialObject i) (rep i)).pow _).integrable_of_moment_or_weight, by
  induction k with
  | zero => simp [(ValuedFiltration.slope_measure_real_univ (D.digitBoxSum γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [ValuedFiltration.radial_norm_sq_eq_slope_second_moment]
    refine (D.digit_box_even_moment_recursion hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    simp [Nat.mul_succ]
    ring⟩
end SingleDigitFiltrationSystem

/-- Finite convolutions of admissibly weighted jointly uniform digits satisfy Gaussian bounds on their even moments. -/
theorem SingleDigitFiltrationSystem.finite_digit_box_gaussian_moments (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) {σ} [Fintype σ] [DecidableEq σ]
    {E : σ → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsDigitWeight p (γ α)) :
    HasGaussianEvenMomentBounds (finsetBoxFold Finset.univ fun α ↦ D.specialFiberSingleDigitFiltration (γ α) (E α)) :=
  D.digitBoxSum_has_gaussian_moment_bounds hγ hE hp
end Shukta.DigitFiltrations
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

/-- A prime power filtration assigns a filtration to each residue valued input at the specified depth. -/
abbrev PrimePowerFiltration (W : PrimeFiberFilteredSystem p) j := (DigitSampleSpace → ZMod (p ^ j)) → W.M.F
/-- Convolves the full filtrations of all proper initial truncations of a prime power input. -/
def truncationSumFiltration (W : PrimeFiberFilteredSystem p) j : PrimePowerFiltration W j := fun E ↦ finsetBoxFold (Finset.range j) fun i ↦ kernelPartitionFiltration W (reducedSubspaceHom p i ∘
    E)
/-- Convolves the shifted quotient filtrations after adjoining the coordinate block complement to each one. -/
def shifted_truncation_complement (W : PrimeFiberFilteredSystem p) j (B : DigitBlock) : PrimePowerFiltration W j := fun E ↦
  finsetBoxFold (Finset.range j) fun i ↦ kernelPartitionFiltration W (fun ω ↦ (E ω).val / p ^ i) ⊞₂ B.negateInput W
/-- Convolves the single digit special fiber filtrations with a separately specified weight for each digit. -/
def weightedDigitFiltration (D : SingleDigitFiltrationSystem W) j (γ : ℕ → ℝ → ℝ≥0) : PrimePowerFiltration W j := fun E ↦
  finsetBoxFold (Finset.range j) fun i ↦ D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ E)
abbrev PrimePowerFiltration.up {j} n (x : PrimePowerFiltration W j) : PrimePowerFiltration W n := fun E ↦ x (reducedSubspaceHom p j ∘ E)
/-- Convolves the full lowest digit filtration with a filtration evaluated on the remaining digits. -/
def prependDigitFiltration {j : ℕ} (G : PrimePowerFiltration W j) : PrimePowerFiltration W (j + 1) := fun L ↦ kernelPartitionFiltration W (zmodBaseDigit p 0 ∘ L) ⊞₂ G (dropLowestDigit p j ∘ L)
variable (D : SingleDigitFiltrationSystem W) (η l : ℝ)
/-- Applies the window indicator to each digit and convolves the resulting filtrations. -/
def windowDigitFiltration (j : ℕ) : PrimePowerFiltration W j := weightedDigitFiltration D j fun _ ↦ windowIndicator η l
/-- Applies the complementary window weight to each digit and convolves the results. -/
def complementWindowFiltration (j : ℕ) : PrimePowerFiltration W j := weightedDigitFiltration D j fun _ ↦ 1 - windowIndicator η l
/-- Evaluates the complementary window filtration on the input with the lowest digit removed. -/
def tailComplementFiltration (j : ℕ) : PrimePowerFiltration W (j + 1) := fun L ↦ complementWindowFiltration D η l j (dropLowestDigit p j ∘ L)
/-- Combines the base window weights with contributions at the first and last digits. -/
def successorDigitWeight (j : ℕ) (ϱ : ℝ≥0) γ i :=
  (if i < j then ϱ • windowIndicator η l else 0) + (if i = 0 then γ * (1 - windowIndicator η l) else 0) + if i = j then γ
      * windowIndicator η l else 0
def degreeDefect (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : PrimePowerFiltration W (j + 1) := weightedDigitFiltration D (j + 1) (successorDigitWeight η l j ϱ γ)

structure IsDiscriminantCoprimePrime (j : ℕ) (G : PrimePowerFiltration W j) : Prop where
  is_equivariant_replication_family : IsEquivariantReplicationFamily G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → G (fun ω ↦ β * E ω) = G E
  flat : Le G G
  tendsto_of_approximation : ∀ E, IsLocallyUniform E → IsReductionCompatible (truncationSumFiltration W j E) (G E) (windowDigitFiltration D η l j E)
  mass : ∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (G E) = j * windowLogWidth η
  up_le_prepend_digit : Le (G.up (j + 1)) (prependDigitFiltration G)

variable {D η l} [W.IsDense]
open DigitCombination Function Finset Set Equiv IsDigitWeight And

open ValuedFiltration IsOppositeFiltration in
/-- The truncation sum and shifted complement form an opposite pair compatible with admissible digit filtrations and filtrations outside the coordinate block. -/
theorem truncation_complement_properties {j : ℕ} {B} {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) (hB : B.Is E) :
    IsOppositeFiltration (truncationSumFiltration W j E) (shifted_truncation_complement W j B E) ∧ (IsNonpositiveOnFixedPoints (truncationSumFiltration W j E) ∧ IsFixedOverVariable E (truncationSumFiltration W j E)) ∧
      (IsNonpositiveOnFixedPoints (shifted_truncation_complement W j B E) ∧ B.IsFinitelySupportedSubspace (shifted_truncation_complement W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsDigitWeight p (γ i)) → IsSplitAlongFiltration (truncationSumFiltration W j E) (shifted_truncation_complement W j B E) (weightedDigitFiltration D j
          γ E)) ∧
      ∀ y, B.IsOffDivisor W y → IsSplitAlongFiltration (truncationSumFiltration W j E) (shifted_truncation_complement W j B E) y := by
  choose pair pos neg digit top off using fun i (hi : i ∈ _) ↦
    let a := mem_range_le hi
    digit_set_opposite_pair hE hB (range_mono a) (partition_truncate_eq_low_digits a) $
      congrArg (· ⊞₂ B.negateInput W) $ partition_div_pow_eq_high_digits a
  have pm i hi s := partition_digit_set_mem_cone (s := s) hE (is_cone_compatible_with_opposites $ pair i hi)
    (digit i hi · · _ $ partitionFiltration_fixed_by_stabilizer $ hE.1.comp _)
  obtain ⟨o, hn, hc, bp⟩ := finset_box_opposites _ pair
    (fun i hi l hl ↦ ⟨by simp_all [partition_truncate_eq_low_digits $ mem_range_le hl, le_of_lt],
      (is_cone_compatible_with_opposites $ pair i hi).box _ (by simp_all [partition_div_pow_eq_high_digits $ mem_range_le hl]) _ $ top i hi⟩) pos neg
  refine ⟨o, ⟨hn, (fixed_over_variable_is_closed_cone E).1.finsetBoxFold fun _ _ ↦
    (partitionFiltration_fixed_by_stabilizer $ hE.1.comp _).mono $ determined_by_of_comp _ _⟩,
    ⟨hc, (block_fixed_set_is_closed_cone B).1.finsetBoxFold fun i _ ↦
      (block_fixed_set_is_closed_cone B).1.box _
        (((partitionFiltration_fixed_by_stabilizer $ hE.1.comp (·.val / p ^ i)).mono $
          determined_by_of_comp _ _).on hB.ge) _ B.finitely_supported_top.2⟩,
    fun γ a ↦ (is_split_along_iff_pairing_sum_zero o _).2 $ bp _ fun i hi ↦ (is_cone_compatible_with_opposites $ pair i hi).finsetBoxFold fun k hk ↦
      let t := by simp_all
      digit i hi k t _ $ (D.eqv _ $ a k).idempotent_fixes_image $ uniform_digit_of_lt_length hE t,
    fun y hy ↦ (is_split_along_iff_pairing_sum_zero o _).2 $ bp _ (off · · y hy)⟩

theorem truncation_sum_equivariant (j : ℕ) : Eqv (truncationSumFiltration W j) := by
  intro g E hE
  simp [truncationSumFiltration, smul_finset_box_fold]
  exact finset_box_fold_congr_on fun i _ ↦ smul_partitionFiltration g $ hE.1.comp _

private theorem uniform_first_tail_indep {j} {L} (hL : IsLocallyUniform L) :
    IsLocallyUniform (zmodBaseDigit p 0 ∘ L) ∧ IsLocallyUniform (dropLowestDigit p j ∘ L) ∧ Indep (zmodBaseDigit p 0 ∘ L) (dropLowestDigit p j ∘ L) :=
  locally_uniform_pair_iff.1 $ uniform_comp_bijective hL $ bijective_low_digit_and_drop j

private theorem full_filtration_eq_first_box_tail {j} {L} (hL : IsLocallyUniform L) :
    kernelPartitionFiltration W L = kernelPartitionFiltration W (zmodBaseDigit p 0 ∘ L) ⊞₂ kernelPartitionFiltration W (dropLowestDigit p j ∘ L) := by
  rw [← (partition_joint_eq_box_of_indep (uniform_first_tail_indep hL).2.2).1]
  exact partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ (bijective_low_digit_and_drop j).1 e)
    fun _ _ e ↦ by simp_all

open Nat in
/-- At successor depth the truncation sum can be decomposed by removing either the lowest digit or the last truncation. -/
theorem truncation_sum_succ {j : ℕ} {L} (hL : IsLocallyUniform L) :
    truncationSumFiltration W (j + 1) L = (j : ℝ≥0) • kernelPartitionFiltration W (zmodBaseDigit p 0 ∘ L) ⊞₂ truncationSumFiltration W j (dropLowestDigit p j ∘ L) ∧
    truncationSumFiltration W (j + 1) L = truncationSumFiltration W j (reducedSubspaceHom p j ∘ L) ⊞₂ kernelPartitionFiltration W (reducedSubspaceHom p j ∘ L) := by
  obtain ⟨_, hc, hd⟩ := exists_flat_cone_all_digit_partitions (W := W) hL
  have hr i (hi : i < j + 1) := (@partition_truncate_eq_low_digits _ _ _ L _ _ W _ hi.le).symm ▸
    partition_digit_set_mem_cone hL hc.is_box_cone_of_additive_cone hd (range_mono hi.le)
  unfold truncationSumFiltration
  constructor
  rw [finset_box_range_succ_head hc hr, partition_truncate_eq_low_digits $ by omega, range_zero,
    partition_empty_digit_set_eq_zero, box_zero_left, ← cast_inj.mpr $ card_range j,
    ← finset_box_const_eq_card_smul, ← finset_box_fold_pointwise_box hc fun _ _ ↦ hd 0 j.succ_pos]
  exact finset_box_fold_congr_on fun i hi ↦ by
    have r := succ_le_succ $ mem_range_le hi
    simpa [comp_def, zmod_digit_truncate i.succ_pos r, ← truncate_commutes_with_drop_digit $ mem_range_le hi]
      using full_filtration_eq_first_box_tail $ hL.comp $ equal_fiber_sizes_truncate r
  intro i hi
  rw [partition_truncate_eq_low_digits $ mem_range_le hi]
  exact partition_digit_set_mem_cone (uniform_first_tail_indep hL).2.1 hc.is_box_cone_of_additive_cone (fun i hi ↦ by
    simpa [comp_def, digit_drop_lowest_digit] using hd _ $ succ_lt_succ hi) $
    range_mono $ mem_range_le hi
  rw [finset_box_range_succ_last hc hr]
  congr 1
  exact finset_box_fold_congr_on fun i hi ↦ by
    simp [comp_def, zmod_truncate_truncate (mem_range_le hi) j.le_succ]

theorem weighted_digit_filtration_regular {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) : IsEquivariantReplicationFamily (weightedDigitFiltration D j γ) :=
  ⟨by
    intro g E hE
    simp [weightedDigitFiltration, smul_finset_box_fold]
    exact finset_box_fold_congr_on fun i hi ↦ D.eqv _ (h i) g _ $ uniform_digit_of_lt_length hE $ mem_range.1 hi,
   fun E hE ↦
    let ⟨_, hc, b, n, _⟩ := D.flat $ uniform_full_digit_tuple hE
    (n _ $ hc.finset_box_fold_mem_cone fun i hi ↦ b _ ⟨i, mem_range.1 hi⟩ $ h i).1⟩

/-- Admissible digit weights give additive and homogeneous filtrations whose pairing is the sum of digitwise product integrals. -/
theorem weighted_digits_add_smul_pairing {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) (h' : ∀ i, IsDigitWeight p (γ'
    i)) (c : ℝ≥0)
    {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) : weightedDigitFiltration D j (γ + γ') E = weightedDigitFiltration D j γ E ⊞₂ weightedDigitFiltration D j γ'
        E ∧
      weightedDigitFiltration D j (c • γ) E = c • weightedDigitFiltration D j γ E ∧
      conePairing (weightedDigitFiltration D j γ E) (weightedDigitFiltration D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨_, hc, b, n, -⟩ := D.flat $ uniform_full_digit_tuple hE
  have m {g : ℕ → _} (a : ∀ i, IsDigitWeight p (g i)) i hi := b _ ⟨i, mem_range.1 hi⟩ $ a i
  have u {i} (hi : i ∈ _) := uniform_digit_of_lt_length hE $ mem_range.1 hi
  refine ⟨(finset_box_fold_congr_on fun i hi ↦ D.add (h i) (h' i) $ u hi).trans $
    finset_box_fold_pointwise_box hc (m h) $ m h',
    (finset_box_fold_congr_on fun i hi ↦ D.smul (h i) (u hi) c).trans (smul_box_fold_finset ..).symm, ?_⟩
  erw [pairing_finset_box_eq_sum hc (hc.finset_box_fold_mem_cone $ m h) $ m h']
  exact sum_congr rfl fun k hk ↦ by
    rw [cone_pairing_comm, pairing_finset_box_eq_sum hc (m h' k hk) $ m h,
      sum_eq_single_of_mem k hk fun i hi hik ↦ pairing_eq_zero_of_indep
        (indep_digits_of_ne hE (mem_range.1 hk) (mem_range.1 hi) hik.symm)
        (n _ $ m h' k hk).1
        ((D.eqv _ $ h' k).idempotent_fixes_image $ u hk) $ (D.eqv _ $ h i).idempotent_fixes_image $ u hi,
      cone_pairing_comm, D.cone_pairing_eq_joint_moment (h k) (h' k) $ u hk]

theorem weighted_digits_one_eq_full {j : ℕ} {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) : weightedDigitFiltration D j (fun _ ↦ 1) E = kernelPartitionFiltration W
    E := by
  obtain ⟨_, hc, hd⟩ := exists_flat_cone_all_digit_partitions (W := W) hE
  rw [partition_eq_full_digit_tuple, partition_digits_eq_finset_box hE hc hd subset_rfl]
  exact finset_box_fold_congr_on fun i hi ↦ D.one _ $ uniform_digit_of_lt_length hE $ mem_range.1 hi

theorem weighted_digits_up_eq_zero_extend {j n} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i)) {E}
    (hE : IsLocallyUniform E) : (weightedDigitFiltration D j γ).up n E = weightedDigitFiltration D n (fun i ↦ if i < j then γ i else 0) E := by
  obtain ⟨_, hc, b, -⟩ := D.flat $ uniform_full_digit_tuple hE
  unfold weightedDigitFiltration
  rw [finset_box_range_eq_of_tail_zero hc h (fun i hi ↦ b _ ⟨i, hi.trans_le h⟩ $ by simp_all)
    fun i hi t ↦ by simp [not_lt.2 hi, D.inducedConstruction $ uniform_digit_of_lt_length hE t]]
  exact finset_box_fold_congr_on fun i hi ↦ by simp_all [comp_def, zmod_digit_truncate _ h]

theorem level_approx_pull_forward {j n : ℕ} (h : j ≤ n) {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) {x x' : W.M.F}
    (hx : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) x) (hx' : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) x') (hn : IsReductionCompatible (truncationSumFiltration W j (reducedSubspaceHom p j ∘ E)) x x')
        :
    IsReductionCompatible (truncationSumFiltration W n E) x x' := by
  induction h with
  | refl => simpa [comp_def, zmod_truncate_same_exponent] using hn
  | @step m h ih =>
    have u := hE.comp $ equal_fiber_sizes_truncate m.le_succ
    specialize ih u
    obtain ⟨B, b⟩ := exists_block_of_uniform u
    have t := determined_by_of_comp (reducedSubspaceHom p j) $ reducedSubspaceHom p m ∘ E
    simp [comp_def, zmod_truncate_truncate h m.le_succ] at t ih
    have f {z : W.M.F} (a : IsFixedOverVariable _ z) := DigitBlock.compatible_of_block_supported $ a.on b.ge
    have d := f $ (truncation_sum_equivariant _).idempotent_fixes_image u
    rw [(truncation_sum_succ hE).2, ← b.top]
    exact ray_equiv_box_direction (ih hx hx' hn) B.opposite_pairs B.opposite_pairs
      (f $ hx.mono t) d (f $ hx'.mono t) d

theorem IsReductionCompatible.zmodBaseDigit {j : ℕ} {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsDigitWeight p (γ i)) {x : W.M.F} (h : IsReductionCompatible (truncationSumFiltration W j E) x (weightedDigitFiltration D j γ E)) :
    (∀ t : ℝ≥0, IsNonpositiveOnFixedPoints (x ⊞₂ t • truncationSumFiltration W j E)) ∧ HasGaussianEvenMomentBounds x := by
  obtain ⟨_, b⟩ := exists_block_of_uniform hE
  obtain ⟨o, ⟨a, x⟩, ⟨c, y⟩, k, -⟩ := truncation_complement_properties (D := D) hE b
  refine ⟨h.replication_bound o (k γ hγ) ((weighted_digit_filtration_regular hγ).replication_bound E hE)
    fun _ ↦ imp_right left ∘ compatible_with_invariant_of_opposite o
      ⟨a, x.finite_support_of_local_fixedness hE.1⟩ ⟨c, y.finite_support_of_local_fixedness⟩, ?_⟩
  obtain ⟨_, t, d, -⟩ := D.flat $ uniform_full_digit_tuple hE
  unfold HasGaussianEvenMomentBounds
  rw [h.slopeMeasure.1, h.slopeMeasure.2.1, weightedDigitFiltration, finset_box_range_eq_fin_univ t fun i hi ↦ d _ ⟨i, hi⟩ $ hγ i]
  exact D.finite_digit_box_gaussian_moments hp (uniform_full_digit_tuple hE) _ (hγ ·)

private theorem complement_window_weight_admissible η l (_ : ℕ) : IsDigitWeight p (1 - windowIndicator η l) :=
  (IsDigitWeight.const 1).subtractProfiles (@isDigitWeight_windowIndicator p _ η l).1

theorem successor_digit_weight_admissible {j} {ϱ} {γ} (hγ : IsDigitWeight p γ) i : IsDigitWeight p (successorDigitWeight η l j ϱ
    γ i) := by
  unfold successorDigitWeight
  split_ifs
  all_goals apply_rules [add, IsDigitWeight.const, smul, mul, isDigitWeight_windowIndicator, complement_window_weight_admissible]

/-- The successor pairing is the product of the base coefficients times the base mass plus the integral of the product of the new weights. -/
theorem successor_digit_pairing (h : FlatLocus p η l) {j} {ϱ shiftLevelAlt} {γ γ'} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')
    {L} (hL : IsLocallyUniform L) : conePairing (degreeDefect D η l j ϱ γ L) (degreeDefect D η l j shiftLevelAlt γ' L) =
      ϱ * shiftLevelAlt * (j * windowLogWidth η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logDigitMeasure p := by
  have := D.isFiniteMeasure_digit_system
  have F {g} (a : IsDigitWeight p g) := a.profile_value_bound D.measure_compl_digit_interval
  erw [(weighted_digits_add_smul_pairing (successor_digit_weight_admissible hγ) (successor_digit_weight_admissible hγ') 0 hL).2.2,
    ← integral_finsetSum _ fun i _ ↦
      (F $ successor_digit_weight_admissible hγ i).integrable_mul $ F $ successor_digit_weight_admissible hγ' i,
    ← h.integrals_window_indicator_moments.1, ← D.digit_measure_eq_logDigitMeasure $ by linarith [h.seven_le_prime],
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((((F $ isDigitWeight_windowIndicator η l).integrable (by simp)).const_mul _).const_mul _) $ (F hγ).integrable_mul $ F hγ']
  congr 1
  funext μ
  by_cases μ ∈ truncateAtLevel η l
  all_goals simp_all [successorDigitWeight, ite_apply, windowIndicator]
  simp [sum_range_succ]
  trans ∑ _ ∈ range j, (ϱ : ℝ) * shiftLevelAlt
  exact sum_congr rfl $ by aesop
  simp [mul_comm]
  simp [sum_range_succ']

variable {j} {A A' : PrimePowerFiltration W j}

private theorem prepend_digit_regular (hA : IsEquivariantReplicationFamily A) : IsEquivariantReplicationFamily (prependDigitFiltration A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩
  all_goals obtain ⟨h0, h1, hi⟩ := uniform_first_tail_indep hL
  simp [prependDigitFiltration, smul_box_eq, smul_partitionFiltration g h0.1, hA.eqv g _ h1]
  rfl
  exact (invariant_part_box_of_indep hi (partitionFiltration_replication_bound h0.1)
    (partitionFiltration_fixed_by_stabilizer h0.1) (hA.eqv.idempotent_fixes_image h1)).2 $ hA.replication_bound _ h1

private theorem prepend_digit_mono (hA : Eqv A) (hF : Le A (kernelPartitionFiltration W)) (hA' : Eqv A') (h : Le A A') : Le (prependDigitFiltration A)
    (prependDigitFiltration A') := by
  intro L R hu
  obtain ⟨κ, hk⟩ := @exists_add_carry_of_low_digits p _ j
  let e := ofBijective _ $ @bijective_low_digit_and_drop p _ j
  have split {X} (u : IsLocallyUniform (commonRefinement X R)) :=
    let v := uniform_comp_bijective u ((e.prodCongr e).trans $ prodProdProdComm ..).bijective
    let ⟨d, t, i⟩ := locally_uniform_pair_iff.1 v
    let ⟨l, r, a⟩ := locally_uniform_pair_iff.1 d
    let z := locally_uniform_pair_iff.1 t
    intro (box_product_identities_of_indep i (partitionFiltration_replication_bound l.1)
      (partitionFiltration_replication_bound r.1)
      ((partition_joint_eq_box_of_indep (W := W) a).1 ▸ partitionFiltration_replication_bound d.1)
      ((partitionFiltration_fixed_by_stabilizer l.1).mono $ determined_by_pair_left _ _)
      ((partitionFiltration_fixed_by_stabilizer r.1).mono $ determined_by_pair_right _ _)
      ((hA.idempotent_fixes_image z.1).mono $ determined_by_pair_left _ _)
      ((hA'.idempotent_fixes_image z.2.1).mono $ determined_by_pair_right _ _)).2.2
      $ intro d $ intro z $ intro i a
  simp [e] at split
  obtain ⟨s, d, ⟨x, y, b⟩, i, c⟩ := split hu
  have u := (i.box_assoc_on_compatible_points b).2
  obtain ⟨a, t⟩ := StabilizerProjection.shift x u $ ↿κ ∘ Prod.fst
  have q := StabilizerProjection.indep_right_snd_of_joint i
  have assoc {X} (v : IsLocallyUniform X) (w : Indep _ (commonRefinement X _)) :=
    (box_dist_assoc_of_indep w (partitionFiltration_replication_bound q.1) (partitionFiltration_fixed_by_stabilizer q.1)
      ((hA.idempotent_fixes_image v).mono $ determined_by_pair_left _ _)
      ((hA'.idempotent_fixes_image y).mono $ determined_by_pair_right _ _)).2
  refine (split $ joint_uniform_add_keep_second hu).1.trans $ Eq.trans ?_ s.symm
  simp [lowest_digit_add, hk, add_right_comm _ _ $ κ _ _]
  erw [partitionFiltration_le_self _ _ d, ← (partition_joint_eq_box_of_indep c).1,
    h _ _ $ locally_uniform_pair_iff.2 ⟨a, y, StabilizerProjection.indep_right_snd_of_joint t⟩,
    assoc a (t.box_assoc_on_compatible_points q).2, assoc x i]
  congr 1
  exact box_partition_shift_eq_of_digit_le hA hF x (StabilizerProjection.indep_right_fst_of_joint u) ↿κ


theorem zero_digit_filtration_admissible (h : FlatLocus p η l) : IsDiscriminantCoprimePrime D η l 0 fun _ ↦ 0 := by
  constructor
  all_goals try simp [Le, windowDigitFiltration, weightedDigitFiltration, IsReductionCompatible.reductionChain_refl]
  exact ⟨fun g _ _ ↦ digit_smul_zero g, fun _ _ ↦ replication_bound_zero⟩

namespace IsDiscriminantCoprimePrime
variable (h : FlatLocus p η l) {j : ℕ} {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG

theorem radial_norm_sq_eq_weighted_rank_sum {E} (hE : IsLocallyUniform E) : radialNorm (G E) ^ 2 = j * windowLogWidth η := by
  have w := fun _ : ℕ ↦ @isDigitWeight_windowIndicator p _ η l
  rw [(hG.tendsto_of_approximation E hE).slopeMeasure.2.1, ← cone_pairing_self, windowDigitFiltration,
    (weighted_digits_add_smul_pairing w w 0 hE).2.2, D.digit_measure_eq_logDigitMeasure $ by linarith [h.seven_le_prime],
    ← h.integrals_window_indicator_moments.1]
  simp [windowIndicator, indicator, apply_ite₂, apply_ite]

/-- The filtration and its complement convolve to the full filtration and have zero pairing. -/
theorem box_complement_eq_full_and_orthogonal E (hE : IsLocallyUniform E) : G E ⊞₂ complementWindowFiltration D η l j E = kernelPartitionFiltration W E := by
  obtain ⟨_, b⟩ := exists_block_of_uniform hE
  obtain ⟨o, -, -, k, -⟩ := truncation_complement_properties (D := D) hE b
  have w := fun _ : ℕ ↦ @isDigitWeight_windowIndicator p _ η l
  have c := @complement_window_weight_admissible p _ η l
  obtain ⟨a, -, e⟩ := weighted_digits_add_smul_pairing (D := D) w c 0 hE
  have f := a.symm.trans $ Eq.trans (by
    congr
    ext
    simp [windowIndicator, indicator]
    aesop) $ weighted_digits_one_eq_full hE
  simp [windowIndicator, indicator, apply_ite₂, apply_ite] at e
  have r := hG.tendsto_of_approximation E hE
  have v := le_antisymm ((pairing_le_of_ray_equiv o (k _ w) (k _ c) r (.reductionChain_refl ..)).1.trans_eq e) $
    pairing_invariant_nonneg_of_self_le hG.is_equivariant_replication_family hG.flat hE $
      ((weighted_digit_filtration_regular c).eqv.idempotent_fixes_image hE).fixed_over_finite_digits_of_local hE.1
  refine (ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds ?_ ?_).symm
  erw [← f, radial_norm_sq_box, radial_norm_sq_box, r.slopeMeasure.2.1, v, e]
  rfl
  erw [radial_norm_sq_box, v, hG.radial_norm_sq_eq_weighted_rank_sum h hE, hG.mass E hE,
    ← f, cone_pairing_comm, cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_comm, e]
  simp

theorem le_scaled_partition_of_weight_le : Le G (kernelPartitionFiltration W) :=
  digit_le_congr_on_uniform
    (digit_le_box_right_of_equivariant hG.is_equivariant_replication_family hG.is_equivariant_replication_family.eqv
      (weighted_digit_filtration_regular $ complement_window_weight_admissible η l).eqv hG.flat)
    (by simp) $ hG.box_complement_eq_full_and_orthogonal h

/-- The lifted filtration is regular, flat, bounded by the full filtration, invariant under units, and has the prescribed mass and weighted model. -/
theorem up_filtration_properties {n : ℕ} (hn : j ≤ n) : IsEquivariantReplicationFamily (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (kernelPartitionFiltration W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, IsLocallyUniform E → G.up n (fun ω ↦ β * E ω) = G.up n E) ∧
    (∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (G.up n E) = j * windowLogWidth η) ∧
    ∀ E, IsLocallyUniform E → IsReductionCompatible (truncationSumFiltration W n E) (G.up n E) (weightedDigitFiltration D n (fun i ↦ if i < j then windowIndicator η l else 0)
        E) := by
  have b := @equal_fiber_sizes_truncate p _ _ _ hn
  have a := hG.is_equivariant_replication_family
  refine ⟨equivariant_replication_comp_uniform a b, digit_le_comp_uniform_additive hG.flat b $ zmod_truncate_add hn,
    ?_, ?_, ?_, ?_⟩
  all_goals intro v w
  rw [locally_uniform_pair_iff]
  rintro ⟨x, -, i⟩
  simpa [PrimePowerFiltration.up, comp_def, zmod_truncate_add hn, cone_box_comm] using
    box_partition_shift_eq_of_digit_le a.eqv (hG.le_scaled_partition_of_weight_le h) (x.comp b)
      (i.mono (determined_by_of_comp _ _) fun _ _ ↦ id) $ reducedSubspaceHom p j
  intro u
  simpa [PrimePowerFiltration.up, comp_def, zmod_truncate_mul hn] using
    hG.unit (is_unit_truncate_prime_power hn v.isUnit).unit _ $ u.comp b
  obtain ⟨B, c⟩ := exists_block_of_uniform w
  obtain ⟨_, _, s, e, f⟩ := exists_block_split_for_digit_set w c $ range_mono hn
  have i := indep_disjoint_digit_sets w sdiff_subset (range_mono hn) sdiff_disjoint
  rw [← c.top, s.endpointBounds.1, e.top, f.top, cone_box_comm,
    pairing_box_right_of_indep i (partitionFiltration_replication_bound i.1) (partitionFiltration_fixed_by_stabilizer i.1)
      (partitionFiltration_fixed_by_stabilizer i.2.1) ((a.eqv.idempotent_fixes_image $ w.comp b).mono $
        factors_through_digits_of_agreement fun _ _ t ↦ by simp_all [truncate_eq_iff_low_digits_eq hn]),
    ← partition_truncate_eq_low_digits hn]
  exact hG.mass _ $ w.comp b
  have r := w.comp b
  rw [← weighted_digits_up_eq_zero_extend hn (fun _ ↦ isDigitWeight_windowIndicator η l) w]
  exact level_approx_pull_forward hn w (a.eqv.idempotent_fixes_image r)
    ((weighted_digit_filtration_regular fun _ ↦ isDigitWeight_windowIndicator η l).eqv.idempotent_fixes_image r) $
    hG.tendsto_of_approximation _ r

theorem successor_filtration_regular : IsEquivariantReplicationFamily (prependDigitFiltration G) :=
  prepend_digit_regular hG.is_equivariant_replication_family

theorem tail_complement_filtration_regular : IsEquivariantReplicationFamily (tailComplementFiltration D η l j) :=
  equivariant_replication_comp_uniform (weighted_digit_filtration_regular $ complement_window_weight_admissible η l) $
    equal_fiber_sizes_drop_lowest_digit j

theorem prepend_box_tail_complement_eq_full {L} (hL : IsLocallyUniform L) : prependDigitFiltration G L ⊞₂ tailComplementFiltration D η l j L = kernelPartitionFiltration W L := by
  obtain ⟨h0, h1, hi⟩ := uniform_first_tail_indep hL
  erw [← (box_dist_assoc_of_indep hi (partitionFiltration_replication_bound h0.1)
      (partitionFiltration_fixed_by_stabilizer h0.1) (hG.is_equivariant_replication_family.eqv.idempotent_fixes_image h1)
      ((weighted_digit_filtration_regular $ complement_window_weight_admissible η l).eqv.idempotent_fixes_image h1)).2,
    hG.box_complement_eq_full_and_orthogonal h _ h1, full_filtration_eq_first_box_tail hL]

/-- The pairing of the prepended filtration with the full filtration and its squared norm both equal the base mass plus log p. -/
theorem prepend_digit_pairing_and_norm_sq {L} (hL : IsLocallyUniform L) : conePairing (kernelPartitionFiltration W L) (prependDigitFiltration G L) = Real.log p + j * windowLogWidth η ∧
    radialNorm (prependDigitFiltration G L) ^ 2 = Real.log p + j * windowLogWidth η := by
  obtain ⟨x, y, i⟩ := uniform_first_tail_indep hL
  have g := hG.is_equivariant_replication_family.eqv.idempotent_fixes_image y
  have f {z} (a : IsFixedOverVariable _ z) := (pairing_box_scaled_indep_split i (partitionFiltration_replication_bound x.1)
    (partitionFiltration_fixed_by_stabilizer x.1) a g 1 1).1
  simpa [prependDigitFiltration, full_filtration_eq_first_box_tail hL, cone_pairing_self, norm_sq_partitionFiltration x.1,
    x.H, hG.mass _ y, hG.radial_norm_sq_eq_weighted_rank_sum h y] using
      intro (f $ partitionFiltration_fixed_by_stabilizer y.1) $ f g

theorem prepend_digit_unit_invariant (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsLocallyUniform L) : prependDigitFiltration G (fun ω ↦ β * L ω) = prependDigitFiltration G
    L := by
  obtain ⟨_, y, i⟩ := uniform_first_tail_indep hL
  obtain ⟨κ, hk⟩ := exists_mul_carry_of_low_digit j β.1
  simp [prependDigitFiltration, comp_def, lowest_digit_mul, hk]
  erw [SpecialFiberModel.partition_mul_nonzero_eq $ (is_unit_iff_lowest_digit_ne_zero _).1 β.isUnit,
    box_partition_shift_eq_of_digit_le hG.is_equivariant_replication_family.eqv (hG.le_scaled_partition_of_weight_le h)
      (uniform_comp_bijective y (Units.mulLeft (is_unit_truncate_prime_power j.le_succ β.isUnit).unit).bijective)
      (i.symm.mono (determined_by_of_comp _ _) fun _ _ ↦ id) κ, hG.unit _ _ y]
  rfl

theorem prepend_digit_flat : Le (prependDigitFiltration G) (prependDigitFiltration G) :=
  prepend_digit_mono hG.is_equivariant_replication_family.eqv (hG.le_scaled_partition_of_weight_le h)
    hG.is_equivariant_replication_family.eqv hG.flat

theorem prepend_digit_le_full : Le (prependDigitFiltration G) (kernelPartitionFiltration W) :=
  have f := hG.successor_filtration_regular h
  digit_le_congr_on_uniform (digit_le_box_right_of_equivariant f f.eqv (hG.tail_complement_filtration_regular h).eqv $
    hG.prepend_digit_flat h) (by simp) fun _ ↦ hG.prepend_box_tail_complement_eq_full h

theorem prepend_digit_box_prime_shear {L L' : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform (commonRefinement L L')) :
    prependDigitFiltration G (fun ω ↦ L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      prependDigitFiltration G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨_, u, i⟩ := locally_uniform_pair_iff.1 $ by simpa [comp_def] using uniform_comp_bijective (joint_uniform_comp_uniform_maps hL (equal_fiber_sizes_of_equiv $ .ofBijective _ $
    bijective_low_digit_and_drop j) $ equal_fiber_sizes_truncate j.le_succ) (prodAssoc ..).bijective
  obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 u
  have f := hG.is_equivariant_replication_family.eqv
  have r {x} (t : IsFixedOverVariable _ x) := (box_dist_assoc_of_indep i (partitionFiltration_replication_bound i.1)
    (partitionFiltration_fixed_by_stabilizer i.1) t ((f.idempotent_fixes_image b).mono $ determined_by_pair_right _ _)).2
  simp [prependDigitFiltration, PrimePowerFiltration.up, comp_def,
    ← shift_digit_truncation_eq_mul_base, drop_digit_and_low_digit_add_shift]
  rw [← r $ (f.idempotent_fixes_image $ DigitProbabilityLemmas.locally_uniform_fst_of_pair $ joint_uniform_add_keep_second u).mono
    fun _ _ e ↦ by simp_all, hG.flat _ _ u,
    r $ (f.idempotent_fixes_image a).mono $ determined_by_pair_left _ _]

/-- The prepended filtration pairs with the lift by the base mass, the tail complement pairs to zero, and nonnegative combinations remain nonnegative. -/
theorem prepend_pairings_and_box_nonnegative {L} (hL : IsLocallyUniform L) : conePairing (prependDigitFiltration G L) (G.up (j + 1) L) = j * windowLogWidth η ∧
    conePairing (tailComplementFiltration D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, IsNonpositiveOnFixedPoints (a • prependDigitFiltration G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨u, t, l', -, m, -⟩ := hG.up_filtration_properties h j.le_succ
  have f := hG.successor_filtration_regular h
  have c := hG.tail_complement_filtration_regular h
  have x := f.eqv.idempotent_fixes_image hL
  have y := c.eqv.idempotent_fixes_image hL
  have p := norm_sq_sub_error_le_pairing (f := id) u (ϱ := 1) (by simp_all) hL.1 hL x $
    exact_shift_of_digit_le_uniform hG.up_le_prepend_digit hL
  have z := pairing_invariant_nonneg_of_self_le u t hL $ y.fixed_over_finite_digits_of_local hL.1
  have e := hG.prepend_box_tail_complement_eq_full h hL
  have m := (cone_pairing_comm ..).trans $ m L hL
  have r := (pairing_sum_le_pairing_box ..).trans_eq $ (congrArg _ e).trans m
  simp [hG.radial_norm_sq_eq_weighted_rank_sum h (hL.comp $ equal_fiber_sizes_truncate j.le_succ)] at p
  obtain ⟨B, b⟩ := exists_block_of_uniform hL
  have a := x.on b.ge
  obtain ⟨o, w, v, k⟩ := complementPair ⟨f.replication_bound L hL, a⟩ ⟨c.replication_bound L hL, y.on b.ge⟩ $ e.trans b.top.symm
  refine ⟨?_, ?_, fun s q ↦ ?_⟩
  all_goals try rw [cone_pairing_comm]
                linarith
  rw [cone_box_comm]
  refine (replication_bound_box_either_opposite o ⟨f.replication_bound L hL, a.finite_support_of_local_fixedness⟩
    ⟨w, v.finite_support_of_local_fixedness⟩ ((u.replication_bound L hL).smul q)
    ((k _ $ (block_fixed_set_is_closed_cone B).1.smul q _ $ (u.eqv.idempotent_fixes_image hL).on b.ge).2 ?_) s).1
  simp [b.top, cone_pairing_smul_left, ← mul_add]
  nlinarith

/-- The prepended and lifted filtrations agree asymptotically with their respective weighted digit models. -/
theorem prepend_and_up_equiv_weighted {L} (hL : IsLocallyUniform L) : IsReductionCompatible (truncationSumFiltration W (j + 1) L) (prependDigitFiltration G L) (degreeDefect D η l j 1 1 L) ∧
    IsReductionCompatible (truncationSumFiltration W (j + 1) L) (G.up (j + 1) L) (degreeDefect D η l j 1 0 L) := by
  obtain ⟨x, y, i⟩ := uniform_first_tail_indep hL
  unfold degreeDefect
  constructor
  convert segment_relation_box_indep_factor i (partitionFiltration_replication_bound x.1)
    (partitionFiltration_fixed_by_stabilizer x.1) ((truncation_sum_equivariant _).idempotent_fixes_image y)
    (hG.is_equivariant_replication_family.eqv.idempotent_fixes_image y)
    ((weighted_digit_filtration_regular fun _ ↦ isDigitWeight_windowIndicator η l).eqv.idempotent_fixes_image y)
    j $ hG.tendsto_of_approximation _ y using 1
  exact (truncation_sum_succ hL).1
  rfl
  obtain ⟨_, t, b, -⟩ := D.flat $ uniform_full_digit_tuple hL
  refine (finset_box_range_succ_head t fun i hi ↦ b _ ⟨i, hi⟩ $ successor_digit_weight_admissible (.const 1) i).trans ?_
  congr 1
  convert D.one _ x using 2
  ext
  cases j <;> simp [successorDigitWeight, windowIndicator, indicator, apply_ite₂, apply_ite]
  exact finset_box_fold_congr_on fun i hi ↦ by
    simp [successorDigitWeight, comp_def, digit_drop_lowest_digit]
    split_ifs
    all_goals simp_all
    omega
  convert (hG.up_filtration_properties h j.le_succ).2.2.2.2.2 L hL using 4
  simp [successorDigitWeight]

theorem next_up_le_prepend_of_between {G' : PrimePowerFiltration W (j + 1)} (hG' : IsEquivariantReplicationFamily G') (hF : Le G' (kernelPartitionFiltration W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (prependDigitFiltration G)) : Le (G'.up (j + 2)) (prependDigitFiltration G') := by
  obtain ⟨u, -, f, -⟩ := hG.up_filtration_properties h j.le_succ
  have e := @equal_fiber_sizes_truncate p _ _ _ j.succ.le_succ
  refine Le.trans (hG'.eqv.comp e) (equivariant_replication_comp_uniform (hG.successor_filtration_regular h) e)
    (prepend_digit_regular hG').eqv (digit_le_comp_uniform_additive h₂ e $ zmod_truncate_add $ by omega) ?_
  simpa [Le, PrimePowerFiltration.up, prependDigitFiltration, comp_def, zmod_digit_truncate j.succ_pos j.succ.le_succ,
    truncate_commutes_with_drop_digit j.le_succ] using prepend_digit_mono u.eqv f hG'.eqv h₁

end IsDiscriminantCoprimePrime

end Shukta.DigitFiltrations
end
end
section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space Finset SpecialFiberModel DigitProbabilityLemmas ValuedFiltration RankedSubspaceSystem PolynomialFiltrations.CompletedFamilyFiltration ZMod Equiv Finsupp

section
namespace RelativeFiltrationLimits
section SubspaceSystemAction

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {Γ : Type} [Group Γ]

def toF (a : SubspaceSystemAction Γ M) : RankedSubspaceSystem.SubspaceSystemAction Γ M := ⟨a.toSubspaceSystemAction, a.subspaceRank⟩

/-- Repackages an action on a ranked subspace system as an action in the digit filtration construction. -/
def fromRankedAction (a : RankedSubspaceSystem.SubspaceSystemAction Γ M) : SubspaceSystemAction Γ M := ⟨a.toSubspaceSystemAction, a.subspaceRank⟩

end SubspaceSystemAction

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_map_prime_field_univ (f : M.F → ℝ) :
    ∑ v ∈ C.map (primePointEmbedding (K := PrimeFieldClosure p) p), f (z (Function.invFun (primePointEmbedding p) v)) = ∑ v ∈ C, f (z v) := by
  simp
end RelativeFiltrationLimits
end

section
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

/-- There is an equivariant normalized extension preserving every projective convolution satisfying the pairing bound. -/
theorem exists_equivariant_plane_conv_extension (a : SubspaceSystemAction Γ M) (V : M.F) (h : ∀ g, a.actOnFiltration2 g V = V) :
    ∃ (N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (V' : N.F) (b : SubspaceSystemAction Γ N), RankedSubspaceSystem.IsAsymptoticFiltrationModel d V V' ∧
      (∀ g, b.actOnFiltration2 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
        (b.hom g).app ι (d.gradedTarget ι S) = d.gradedTarget ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        conePairing V (realPlaceFourierKernel p C z s) ≤ ∑ v ∈ C, conePairing V (z v) →
          d.actOnFiltration2 (realPlaceFourierKernel p C z s) = realPlaceFourierKernel p C (fun v ↦ d.actOnFiltration2 (z v)) s :=
  let ⟨D, _, N, U, V', b, hD, H⟩ := exists_chain_ultraproduct_model M V (RelativeFiltrationLimits.toF a) h
  ⟨N, _, V', RelativeFiltrationLimits.fromRankedAction b, H.2.1, H.2.2.2.1, fun g ι _ S ↦ (H.2.2.1 g ι S).symm,
    fun C z s hs ↦
    ultra_chain_grade_conv p _ _ _ D U hD (RelativeFiltrationLimits.sum_map_prime_field_univ C z (conePairing V) ▸ hs)⟩

/-- There is a normalized extension preserving every projective convolution satisfying the pairing bound. -/
theorem exists_extension_preserving_plane_conv (V : M.F) :
    ∃ (N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (V' : N.F), RankedSubspaceSystem.IsAsymptoticFiltrationModel d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        conePairing V (realPlaceFourierKernel p C z s) ≤ ∑ v ∈ C, conePairing V (z v) →
          d.actOnFiltration2 (realPlaceFourierKernel p C z s) = realPlaceFourierKernel p C (fun v => d.actOnFiltration2 (z v)) s :=
  let ⟨N, d, V', _, h⟩ :=
    exists_equivariant_plane_conv_extension (RelativeFiltrationLimits.fromRankedAction (SubspaceSystemAction.triv Unit _)) V fun _ ↦ rfl
  ⟨N, d, V', h.1, h.2.2.2⟩
end

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

/-- Convolves the truncation sum filtrations of all entries of a finite frame. -/
def frameTruncationSum (W : PrimeFiberFilteredSystem p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  finsetBoxFold Finset.univ fun α => truncationSumFiltration W n (E α)

def windowLogLinearForm {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → DigitSampleSpace → R) : DigitSampleSpace → R :=
  fun ω => ∑ α, a α * E α ω

/-- Combines the indicated input digits using the reductions of the coefficients modulo p. -/
def linearCombinationAtDigit {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) : DigitSampleSpace → ZMod p :=
  windowLogLinearForm (fun α => zmodBaseDigit p 0 (a α)) fun α => zmodBaseDigit p i ∘ E α

def indexedStep {n : ℕ} (q y : PrimePowerFiltration W n) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (projectiveLinearDigit E₁ E₂ s) ⊞₂ y (projectiveComplementDigit E₁ E₂ s)

/-- Convolves the lifted window filtrations of two inputs. -/
def pairWindowBaseFiltration (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))) : W.M.F :=
  (windowDigitFiltration D η l j).up (j + 1) E₁ ⊞₂ (windowDigitFiltration D η l j).up (j + 1) E₂

/-- Convolves the projective combinations of the lowest and highest digit filtrations using complementary window weights. -/
def endpointDigitPlaneConvolution (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  realPlaceFourierKernel p C (fun v => D.specialFiberSingleDigitFiltration (γ * (1 - windowIndicator η l)) (projectiveLinearDigit (zmodBaseDigit p 0 ∘ E₁) (zmodBaseDigit p 0 ∘ E₂) v)) s ⊞₂
    realPlaceFourierKernel p C (fun v => D.specialFiberSingleDigitFiltration (γ * windowIndicator η l) (projectiveLinearDigit (zmodBaseDigit p j ∘ E₁) (zmodBaseDigit p j ∘ E₂) v)) s
end

section UniformCoordinateFamilies

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → DigitSampleSpace → Γ}

theorem IsLocallyUniform.surjective {Z : DigitSampleSpace → Γ} (h : IsLocallyUniform Z) : Function.Surjective Z := fun c ↦ by
  by_contra hc
  have h0 := h.2 c
  simp [uniformEventProb, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

theorem IsLocallyUniform.uniform_of_same_fibers {Z Z' : DigitSampleSpace → Γ} (h : IsLocallyUniform Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    IsLocallyUniform Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c ↦ Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := by grind
  have hinj : Function.Injective f := fun a b hab ↦ by
    grind
  simpa [hf] using locally_uniform_comp_equiv h (ofBijective f hinj.bijective_of_finite)

theorem uniform_coordinate_partition (he : IsLocallyUniform fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    IsLocallyUniform (commonRefinement (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  locally_uniform_comp_equiv he (piEquivPiSubtypeProd P fun _ ↦ Γ)

/-- Functions determined by complementary coordinate blocks of a uniform frame are independent. -/
theorem indep_of_disjoint_uniform_coordinates (he : IsLocallyUniform fun ω a => e a ω) (P : τ → Prop) {Z : DigitSampleSpace → Δ} {Z' : DigitSampleSpace → Θ}
    (integerNodeProjectiveConv : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (locally_uniform_pair_iff.1 (uniform_coordinate_partition he P)).2.2
    (fun ω ω' hw ↦ integerNodeProjectiveConv ω ω' fun a ha ↦ congrFun hw ⟨a, ha⟩)
    fun ω ω' hw ↦ hZ' ω ω' fun a ha ↦ congrFun hw ⟨a, ha⟩

theorem uniform_pair_of_uniform_frame {E₁ E₂ : DigitSampleSpace → Γ} : (IsLocallyUniform fun ω α => ![E₁, E₂] α ω) ↔ IsLocallyUniform (commonRefinement E₁ E₂) := by
  refine ⟨fun h ↦ locally_uniform_comp_equiv h (finTwoArrowEquiv Γ), fun h ↦ ?_⟩
  convert locally_uniform_comp_equiv h (finTwoArrowEquiv Γ).symm using 2 with ω
  aesop

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense]

/-- The full filtration of an input with the fibers of a selected uniform coordinate family is the convolution of its coordinate filtrations. -/
theorem full_filtration_eq_coord_convolution (he : IsLocallyUniform fun ω a => e a ω) (s : Finset τ) {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    kernelPartitionFiltration W Z = finsetBoxFold s fun a => kernelPartitionFiltration W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 he).2 (x := fun a ↦ kernelPartitionFiltration W (e a))
    fun a ↦ ⟨partitionFiltration_replication_bound ((locally_uniform_pi_iff.1 he).1 a).1, partitionFiltration_fixed_by_stabilizer ((locally_uniform_pi_iff.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [finset_box_fold_eq_zero (by simp), partitionFiltration_eq_of_mutual_factor (Z' := fun _ : DigitSampleSpace ↦ ())
      (fun ω ω' _ ↦ (integerNodeProjectiveConv ω ω').2 (by simp)) (fun _ _ _ ↦ rfl), partitionFiltration_const]
  | insert a s ha ih =>
    rw [finset_box_fold_insert_of_mem_cone hK ha fun i _ ↦ hx i, ← ih (Z := fun ω (b : s) ↦ e b ω)
      (fun ω ω' ↦ by simp [funext_iff]), ← (partition_joint_eq_box_of_indep (indep_of_disjoint_uniform_coordinates he (· = a) (Z := e a)
      (Z' := fun ω (b : s) ↦ e b ω) (fun ω ω' h ↦ h a rfl)
      fun ω ω' h ↦ funext fun b ↦ h b (by grind))).1]
    exact partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ by simp_all [funext_iff]) fun ω ω' h ↦ by simp_all

/-- An input fixed filtration pairs with the full joint filtration as with its own input and pairs to zero with the independent input. -/
theorem pairing_joint_full_of_indep {Z : DigitSampleSpace → Δ} {Z' : DigitSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F} (hy : IsFixedOverVariable Z y) :
    conePairing y (kernelPartitionFiltration W (commonRefinement Z Z')) = conePairing y (kernelPartitionFiltration W Z) ∧ conePairing y (kernelPartitionFiltration W Z') = 0 := by
  refine ⟨?_, by rw [cone_pairing_comm]
                 exact pairing_eq_zero_of_indep (Indep.symm h) (partitionFiltration_replication_bound h.2.1) (partitionFiltration_fixed_by_stabilizer h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := box_product_identities_of_indep (Indep.symm h) (x := kernelPartitionFiltration W Z') (x' := 0) (y := kernelPartitionFiltration W Z) (y' := y)
    (partitionFiltration_replication_bound h.2.1) (fun _ _ ↦ by simp)
    (by simpa using partitionFiltration_replication_bound h.2.1) (partitionFiltration_fixed_by_stabilizer h.2.1) (fun g _ ↦ digit_smul_zero g) (partitionFiltration_fixed_by_stabilizer h.1) hy
  rw [cone_box_comm 0 y, box_zero_right, cone_pairing_zero_right, zero_add] at hip
  rw [(partition_joint_eq_box_of_indep h).1, cone_box_comm, cone_pairing_comm, hip, cone_pairing_comm]

end UniformCoordinateFamilies

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem mod_pow_eq_iff_digits_eq (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by grind
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← mod_pow_eq_iff_digits_eq p a b i]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem truncation_eq_iff_digits_eq {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    reducedSubspaceHom p i x = reducedSubspaceHom p i y ↔ ∀ k < i, zmodBaseDigit p k x = zmodBaseDigit p k y := by
  simp only [reducedSubspaceHom, zmodBaseDigit, natCast_eq_natCast_iff']
  exact mod_pow_eq_iff_digits_eq p x.val y.val i

/-- Reassembles a prime power input from digitwise linear combinations with coefficients reduced modulo p. -/
def carrylessFrameCombination (a : σ → ZMod (p ^ n)) (E : σ → DigitSampleSpace → ZMod (p ^ n)) : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦
  (Equiv.ofBijective _ (bijective_prime_power_digit_expansion n)).symm fun i : Fin n ↦ linearCombinationAtDigit i a E ω

theorem digit_carryless_frame_combination (a : σ → ZMod (p ^ n)) (E : σ → DigitSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmodBaseDigit p i ∘ carrylessFrameCombination a E = linearCombinationAtDigit i a E :=
  funext fun ω ↦ congrFun ((ofBijective _ (bijective_prime_power_digit_expansion (p := p) n)).apply_symm_apply
    (fun j : Fin n ↦ linearCombinationAtDigit j a E ω)) ⟨i, hi⟩

/-- Two frames have the same truncation fibers when equality of their truncated tuples defines the same relation at every depth. -/
def SameTruncationFibers (E L : σ → DigitSampleSpace → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, reducedSubspaceHom p i (E α ω) = reducedSubspaceHom p i (E α ω')) ↔ ∀ α, reducedSubspaceHom p i (L α ω) = reducedSubspaceHom p i (L α ω')

variable [DecidableEq σ] {E L : σ → DigitSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem SameTruncationFibers.integerMatrixKernelPart (h : SameTruncationFibers E L) (ω ω' : DigitSampleSpace) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [zmod_truncate_same_exponent, funext_iff] using h n le_rfl ω ω'

theorem SameTruncationFibers.unitIntervalMeasure (h : SameTruncationFibers E L) (hE : IsLocallyUniform fun ω α => E α ω) : IsLocallyUniform fun ω α => L α ω :=
  hE.uniform_of_same_fibers h.integerMatrixKernelPart

theorem same_truncation_fibers_of_unit_matrix (E : σ → DigitSampleSpace → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    SameTruncationFibers E fun α => windowLogLinearForm (g α) E := by
  intro i hi ω ω'
  set M := (castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α ↦ reducedSubspaceHom p i (windowLogLinearForm (g α) E ω)) = M.mulVec fun β ↦ reducedSubspaceHom p i (E β ω) := by
    intro ω
    funext α
    simp [windowLogLinearForm, zmod_truncate_eq_cast_hom hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem zero_digit_eq_cast_hom (x : ZMod (p ^ (n + 1))) :
    zmodBaseDigit p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [zmodBaseDigit]

theorem same_truncation_fibers_carryless_matrix (E : σ → DigitSampleSpace → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    SameTruncationFibers E fun α ↦ carrylessFrameCombination (g α) E := by
  intro i hi ω ω'
  set M := (castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α ↦ zmodBaseDigit p k (carrylessFrameCombination (g α) E ω)) = M.mulVec fun β ↦ zmodBaseDigit p k (E β ω) := by
    intro k hk ω
    funext α
    rw [← Function.comp_apply (f := zmodBaseDigit p k), digit_carryless_frame_combination _ _ hk]
    simp [linearCombinationAtDigit, windowLogLinearForm, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Function.comp, zero_digit_eq_cast_hom]
  have hk : ∀ k < i, ((∀ α, zmodBaseDigit p k (carrylessFrameCombination (g α) E ω) = zmodBaseDigit p k (carrylessFrameCombination (g α) E ω')) ↔
      ∀ β, zmodBaseDigit p k (E β ω) = zmodBaseDigit p k (E β ω')) := fun k hki ↦ by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  simp [truncation_eq_iff_digits_eq hi]
  aesop

theorem uniform_full_digit_tuple (hE : IsLocallyUniform fun ω α => E α ω) :
    IsLocallyUniform fun ω (a : σ × Fin n) => (zmodBaseDigit p a.2 ∘ E a.1) ω :=
  locally_uniform_comp_equiv hE ((piCongrRight fun _ ↦
    ofBijective _ (bijective_prime_power_digit_expansion (p := p) n)).trans (curry _ _ _).symm)

end Frames

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {σ : Type} [Fintype σ] {n : ℕ}

/-- Returns the tuple of all frame entries truncated to the specified number of low digits. -/
abbrev lowerFrameTruncation (i : ℕ) (E : σ → DigitSampleSpace → ZMod (p ^ n)) : DigitSampleSpace → σ → ZMod (p ^ i) := fun ω α => reducedSubspaceHom p i (E α ω)

/-- Returns the upper digit tuple of a frame beginning at the specified index. -/
abbrev upperFrameDigits (i : ℕ) (E : σ → DigitSampleSpace → ZMod (p ^ n)) : DigitSampleSpace → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a ↦ zmodBaseDigit p a.1.2 (E a.1.1 ω)

/-- A digit frame flat contains the prescribed single digit and coordinate subfamily filtrations and consists of nonnegative filtrations fixed by the frame. -/
structure IsDigitFrameFlat (D : SingleDigitFiltrationSystem W) (E : σ → DigitSampleSpace → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : IsFlatSubcone 𝒦
  specialFiberSingleDigitFiltration : ∀ {γ}, IsDigitWeight p γ → ∀ α, ∀ i < n, D.specialFiberSingleDigitFiltration γ (zmodBaseDigit p i ∘ E α) ∈ 𝒦
  replication_bound : ∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x
  fix : ∀ x ∈ 𝒦, IsFixedOverVariable (fun ω α => E α ω) x
  discretized_realization_degree_bound : ∀ {Δ : Type} (Z : DigitSampleSpace → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → zmodBaseDigit p i (E α ω) = zmodBaseDigit p i (E α ω')) → kernelPartitionFiltration W Z ∈ 𝒦

namespace IsDigitFrameFlat

variable {D : SingleDigitFiltrationSystem W} {E : σ → DigitSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : IsDigitFrameFlat D E 𝒦)

include h

omit [Fintype σ] in
theorem reducedSubspaceHom (α : σ) {i : ℕ} (hi : i ≤ n) : kernelPartitionFiltration W (reducedSubspaceHom p i ∘ E α) ∈ 𝒦 := by
  refine h.discretized_realization_degree_bound _ (fun β k ↦ β = α ∧ k < i) fun ω ω' ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, truncation_eq_iff_digits_eq hi]
  grind

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : kernelPartitionFiltration W (lowerFrameTruncation i E) ∈ 𝒦 := by
  refine h.discretized_realization_degree_bound _ (fun _ k ↦ k < i) fun ω ω' ↦ ?_
  simp [funext_iff, truncation_eq_iff_digits_eq hi]
  grind

omit [Fintype σ] in
theorem truncation_sum_mem_frame_flat (α : σ) : truncationSumFiltration W n (E α) ∈ 𝒦 :=
  h.flat.finset_box_fold_mem_cone fun i hi ↦ h.reducedSubspaceHom α (mem_range.1 hi).le

theorem frame_truncation_sum : frameTruncationSum W n E ∈ 𝒦 :=
  h.flat.finset_box_fold_mem_cone fun α _ ↦ h.truncation_sum_mem_frame_flat α

omit [Fintype σ] in
theorem weightedDigitFiltration {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i)) (α : σ) : weightedDigitFiltration D n γ (E α) ∈ 𝒦 :=
  h.flat.finset_box_fold_mem_cone fun i hi ↦ h.specialFiberSingleDigitFiltration (hγ i) α i (mem_range.1 hi)

end IsDigitFrameFlat

variable [W.IsDense] [DecidableEq σ] {E L : σ → DigitSampleSpace → ZMod (p ^ n)}

/-- Every uniform prime power frame admits a digit frame flat. -/
theorem exists_digit_frame_flat (D : SingleDigitFiltrationSystem W) (hE : IsLocallyUniform fun ω α => E α ω) : ∃ 𝒦, IsDigitFrameFlat D E 𝒦 := by
  classical
  have hF := uniform_full_digit_tuple hE
  obtain ⟨𝒦, hFlatComparison, hSingleDigitMembership, hfix, -⟩ := SingleDigitFiltrationSystem.flat D hF
  refine ⟨𝒦, hFlatComparison, fun hγ α i hi ↦ hSingleDigitMembership _ (α, ⟨i, hi⟩) hγ, fun x hx ↦ (hfix x hx).1,
    fun x hx ↦ (hfix x hx).2.mono fun ω ω' hw ↦ funext fun q ↦ congrArg (zmodBaseDigit p q.2) (congrFun hw q.1),
    fun Z P integerNodeProjectiveConv ↦ ?_⟩
  rw [full_filtration_eq_coord_convolution hF (univ.filter fun q ↦ P q.1 q.2) fun ω ω' ↦ by
    rw [integerNodeProjectiveConv]
    simp [mem_filter, mem_univ, true_and, Fin.forall_iff, Function.comp_apply]]
  refine hFlatComparison.finset_box_fold_mem_cone fun q _ ↦ ?_
  rw [← D.one (zmodBaseDigit p q.2 ∘ E q.1) ((locally_uniform_pi_iff.1 hF).1 q)]
  exact hSingleDigitMembership 1 q isDigitWeight_one

theorem frame_truncation_sum_eq_depth_sum (hE : IsLocallyUniform fun ω α ↦ E α ω) : frameTruncationSum W n E = finsetBoxFold (Finset.range n) fun i ↦ kernelPartitionFiltration W (lowerFrameTruncation i E) := by
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_frame_flat D hE
  unfold frameTruncationSum truncationSumFiltration
  rw [h.flat.flat_convolution_sums_comm (u := fun α i ↦ kernelPartitionFiltration W (reducedSubspaceHom p i ∘ E α)) fun α _ i hi ↦ h.reducedSubspaceHom α (mem_range.1 hi).le]
  exact finset_box_fold_congr_on fun i hi ↦ (full_filtration_eq_coord_convolution (e := fun α ↦ reducedSubspaceHom p i ∘ E α) (by
      let c := castHom (pow_dvd_pow p (mem_range.1 hi).le) (ZMod (p ^ i))
      convert hE.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.compLeft c.toAddMonoidHom σ) fun v ↦
        ⟨fun α ↦ (ringHom_surjective c (v α)).choose, funext fun α ↦ (ringHom_surjective c (v α)).choose_spec⟩) using 1
      funext ω α
      exact zmod_truncate_eq_cast_hom (mem_range.1 hi).le (E α ω))
    univ fun ω ω' ↦ by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem SameTruncationFibers.lower_frame_full_eq_of_same_fibers (h : SameTruncationFibers E L) {i : ℕ} (hi : i ≤ n) : kernelPartitionFiltration W (lowerFrameTruncation i L) = kernelPartitionFiltration W (lowerFrameTruncation i E) :=
  partitionFiltration_eq_of_mutual_factor (fun ω ω' hw ↦ funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw ↦ funext ((h i hi ω ω').2 (congrFun hw))

theorem SameTruncationFibers.frame_truncation_sum (h : SameTruncationFibers E L) (hE : IsLocallyUniform fun ω α ↦ E α ω) : frameTruncationSum W n L = frameTruncationSum W n E := by
  rw [frame_truncation_sum_eq_depth_sum (h.unitIntervalMeasure hE), frame_truncation_sum_eq_depth_sum hE]
  exact finset_box_fold_congr_on fun i hi ↦ h.lower_frame_full_eq_of_same_fibers (mem_range.1 hi).le

theorem lower_frame_indep_upper_digits (hE : IsLocallyUniform fun ω α ↦ E α ω) {i : ℕ} (hi : i ≤ n) : Indep (lowerFrameTruncation i E) (upperFrameDigits i E) :=
  indep_of_disjoint_uniform_coordinates (uniform_full_digit_tuple hE) (fun q ↦ (q.2 : ℕ) < i)
    (fun ω ω' hd ↦ funext fun α ↦ (truncation_eq_iff_digits_eq hi _ _).2 fun k hk ↦ hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd ↦ funext fun a ↦ hd a.1 (not_lt.2 a.2)

private theorem outside_block_of_negligible_filtration (B : DigitBlock) {q : W.M.F} (hq : IsGloballyDigitFixed q) : B.IsOffDivisor W q :=
  IsFixedOffCoordinates.complCoordPartition (I := ∅) (fun g _ _ _ ↦ by rw [hq B.g⁻¹, hq g]) (disjoint_empty_right _)

omit [W.IsDense] in
private theorem block_support_smul {B : DigitBlock} {y : W.M.F} (hy : B.IsFinitelySupportedSubspace y) (c : ℝ≥0) : B.IsFinitelySupportedSubspace (c • y) := by
  show IsFixedOffCoordinates B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd ↦ by rw [smul_comm, hy g I' hr hd]

/-- Completing a block supported filtration to a scaled full filtration yields an opposite with a pairing criterion for compatibility. -/
theorem opposite_from_block_completion {B : DigitBlock} {x setupCost : W.M.F} (hxc : IsNonpositiveOnFixedPoints setupCost ∧ B.IsFinitelySupportedSubspace setupCost) (hx : B.IsFinitelySupportedSubspace x) {ϱ : ℝ≥0}
    (h : x ⊞₂ setupCost = ϱ • B.top W) : ValuedFiltration.IsOppositeFiltration x (setupCost ⊞₂ ϱ • B.negateInput W) ∧ IsNonpositiveOnFixedPoints (setupCost ⊞₂ ϱ • B.negateInput W) ∧
      B.IsFinitelySupportedSubspace (setupCost ⊞₂ ϱ • B.negateInput W) ∧
      ∀ u, B.IsFinitelySupportedSubspace u → ϱ * conePairing u (B.top W) ≤ conePairing u x + conePairing u setupCost → ValuedFiltration.IsSplitAlongFiltration x (setupCost ⊞₂ ϱ • B.negateInput W) u := by
  have hNormalizationBound : IsNonpositiveOnFixedPoints x := fun q hq ↦ by
    have h1 := pairing_sum_le_pairing_box q x setupCost
    rw [h, cone_pairing_smul_right, cone_pairing_comm q x, cone_pairing_comm q setupCost, pairing_block_away_eq_zero hxc.1 hxc.2 (outside_block_of_negligible_filtration B hq), cone_pairing_comm q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((DigitBlock.replication_bound B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | hShiftNonneg
  · rw [zero_smul_cone_point] at h
    rw [zero_smul_cone_point, box_zero_right]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu ↦ (IsOppositeFiltration.is_split_along_iff_flat_locus h).2 ?_⟩
    have h1 := pairing_sum_le_pairing_box u x setupCost
    rw [h, cone_pairing_zero_right] at h1
    show conePairing u x + conePairing u setupCost = 0
    simp at hu
    linarith
  have hChangeOfBasisEq : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := by simp_all
  obtain ⟨hPreservedCondition, hN, hon, hk⟩ := complementPair ⟨hNormalizationBound.smul _, block_support_smul hx _⟩ ⟨hxc.1.smul _, block_support_smul hxc.2 _⟩ (by rw [← smul_box_distrib, h, smul_smul, inv_mul_cancel₀ hShiftNonneg, one_smul])
  have hPointwiseRewrite : ϱ • (ϱ⁻¹ • setupCost ⊞₂ B.negateInput W) = setupCost ⊞₂ ϱ • B.negateInput W := by rw [smul_box_distrib, hChangeOfBasisEq]
  refine ⟨by simpa only [hChangeOfBasisEq, hPointwiseRewrite] using hPreservedCondition.smul ϱ, hPointwiseRewrite ▸ hN.smul ϱ, hPointwiseRewrite ▸ block_support_smul hon ϱ, fun u hu hle ↦ ?_⟩
  simpa only [hChangeOfBasisEq, hPointwiseRewrite] using hPreservedCondition.is_split_along_scale_pair ((hk u hu).2 (by
    rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hShiftNonneg))]
    linarith)) ϱ

/-- The frame truncation sum admits a block supported opposite compatible with outside filtrations and with filtrations fixed by any individual digit layer. -/
theorem exists_frame_truncation_opposite (hE : IsLocallyUniform fun ω α => E α ω) {B : DigitBlock} (hB : B.Is fun ω α => E α ω) :
    ∃ oppositeFiltration, ValuedFiltration.IsOppositeFiltration (frameTruncationSum W n E) oppositeFiltration ∧ (IsNonpositiveOnFixedPoints (frameTruncationSum W n E) ∧ B.IsFinitelySupportedSubspace (frameTruncationSum W n E)) ∧
      (IsNonpositiveOnFixedPoints oppositeFiltration ∧ B.IsFinitelySupportedSubspace oppositeFiltration) ∧ (∀ y, B.IsOffDivisor W y → ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W n E) oppositeFiltration y) ∧
      ∀ i < n, ∀ y, IsFixedOverVariable (fun ω α => zmodBaseDigit p i (E α ω)) y → ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W n E) oppositeFiltration y := by
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  obtain ⟨𝒦, h⟩ := exists_digit_frame_flat D hE
  have hon : ∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x ∧ B.IsFinitelySupportedSubspace x := fun x hx ↦ ⟨h.replication_bound x hx, (h.fix x hx).on hB.ge⟩
  have hm' : ∀ i ∈ range n, kernelPartitionFiltration W (upperFrameDigits i E) ∈ 𝒦 := fun i _ ↦ h.discretized_realization_degree_bound _ (fun _ k ↦ i ≤ k) fun ω ω' ↦ by
    simp only [funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]
  have hT : ∀ i ≤ n, B.top W = kernelPartitionFiltration W (lowerFrameTruncation i E) ⊞₂ kernelPartitionFiltration W (upperFrameDigits i E) := fun i hi ↦ by
    rw [hB.top, ← (partition_joint_eq_box_of_indep (lower_frame_indep_upper_digits hE hi)).1]
    refine (partitionFiltration_eq_of_mutual_factor (fun ω ω' hw ↦ Prod.ext (funext fun α ↦ congrArg (reducedSubspaceHom p i) (congrFun hw α))
      (funext fun a ↦ congrArg (zmodBaseDigit p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw ↦ funext fun α ↦ ?_).symm
    have h2 := (truncation_eq_iff_digits_eq le_rfl (E α ω) (E α ω')).2 fun k hk ↦ by
      by_cases hki : k < i
      · exact (truncation_eq_iff_digits_eq hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
      · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
    rwa [zmod_truncate_same_exponent, zmod_truncate_same_exponent] at h2
  have hsum : frameTruncationSum W n E ⊞₂ finsetBoxFold (range n) (fun i ↦ kernelPartitionFiltration W (upperFrameDigits i E)) = (n : ℝ≥0) • B.top W := by
    rw [frame_truncation_sum_eq_depth_sum hE, ← h.flat.finset_box_fold_pointwise_box (fun i hi ↦ h.low (mem_range.1 hi).le) hm', show (n : ℝ≥0) = ((range n).card : ℝ≥0) by simp, ← finset_box_const_eq_card_smul]
    exact finset_box_fold_congr_on fun i hi ↦ (hT i (mem_range.1 hi).le).symm
  have hx := hon _ h.frame_truncation_sum
  obtain ⟨hP, hN, hD, hk⟩ := opposite_from_block_completion (hon _ (h.flat.finset_box_fold_mem_cone hm')) hx.2 hsum
  refine ⟨_, hP, hx, ⟨hN, hD⟩, fun y hy ↦ (away_compatible_with_opposite hP hx ⟨hN, hD⟩ hy).1, fun i hi y hy ↦ hk y ((hy.mono fun ω ω' hw ↦ funext fun α ↦ congrArg (zmodBaseDigit p i) (congrFun hw α)).on hB.ge) ?_⟩
  have key : ∀ j ∈ range n, conePairing y (B.top W) = conePairing y (kernelPartitionFiltration W (lowerFrameTruncation j E)) + conePairing y (kernelPartitionFiltration W (upperFrameDigits j E)) := by
    intro j hj
    have hjn := (mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · obtain ⟨e1, e2⟩ := pairing_joint_full_of_indep (lower_frame_indep_upper_digits hE hjn) (hy.mono fun ω ω' hw ↦ funext fun α ↦
        (truncation_eq_iff_digits_eq hjn _ _).1 (congrFun hw α) i hij)
      rw [hT j hjn, ← (partition_joint_eq_box_of_indep (lower_frame_indep_upper_digits hE hjn)).1, e1, e2, add_zero]
    · obtain ⟨e1, e2⟩ := pairing_joint_full_of_indep (lower_frame_indep_upper_digits hE hjn).symm (hy.mono fun ω ω' hw ↦ funext fun α ↦ congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩)
      rw [hT j hjn, cone_box_comm, ← (partition_joint_eq_box_of_indep (lower_frame_indep_upper_digits hE hjn).symm).1, e1, e2, zero_add]
  have hs := sum_congr rfl key
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  rw [frame_truncation_sum_eq_depth_sum hE, NNReal.coe_natCast, hs]
  linarith [pairing_finset_box_fold y (range n) fun j ↦ kernelPartitionFiltration W (lowerFrameTruncation j E), pairing_finset_box_fold y (range n) fun j ↦ kernelPartitionFiltration W (upperFrameDigits j E)]
end

section
section Products

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} {x y V : σ → W.M.F}

/-- Convolving two independent coordinate sums after scaling the second distributes into the corresponding coordinatewise convolutions. -/
theorem box_smul_convolution_of_indep (h : IsIndependentDigitFamily Z) (hx : ∀ α, IsNonpositiveOnFixedPoints (x α) ∧ IsFixedOverVariable (Z α) (x α))
    (hV : ∀ α, IsNonpositiveOnFixedPoints (V α) ∧ IsFixedOverVariable (Z α) (V α)) (hs : ∀ α, IsNonpositiveOnFixedPoints (x α ⊞₂ V α)) (t : ℝ≥0) :
    finsetBoxFold Finset.univ x ⊞₂ t • finsetBoxFold Finset.univ V = finsetBoxFold Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), IsGloballyDigitFixed q → conePairing (x α) q = 0 ∧ conePairing (V α) q = 0 := fun α q hq ↦
    ⟨(hx α).1.pairing_invariant_eq_zero ((hx α).2.finite_support_of_local_fixedness (h.1 α)) hq,
      (hV α).1.pairing_invariant_eq_zero ((hV α).2.finite_support_of_local_fixedness (h.1 α)) hq⟩
  have hind : Indep (fun ω α ↦ Z α ω) (fun _ : DigitSampleSpace ↦ ()) := by
    refine ⟨Loc.indexedSubspaceProduct h.1, ⟨∅, fun _ _ _ ↦ rfl⟩, fun c z ↦ ?_⟩
    simp [uniformEventProb]
  rw [smul_box_fold_finset]
  exact (finset_box_independent_cones h hind (fun α ↦ let hf := two_generator_cone_is_additive (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) (by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨replication_bound_smul_box (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (fixed_over_variable_is_closed_cone _).1.box _ ((fixed_over_variable_is_closed_cone _).1.smul a _ (hx α).2) _ ((fixed_over_variable_is_closed_cone _).1.smul b _ (hV α).2)⟩)
    (fun α ↦ ⟨1, 0, by simp⟩)
    (fun α ↦ ⟨0, t, by simp⟩) (fixed_over_variable_is_closed_cone _).1.zero
    (fixed_over_variable_is_closed_cone _).1.zero).2.2.2

/-- Coordinatewise relative equivalences for compatible nonnegative filtrations combine to a relative equivalence of their convolutions. -/
theorem convolution_equiv_of_coordinate_equiv (h : IsIndependentDigitFamily Z) (hx : ∀ α, IsNonpositiveOnFixedPoints (x α) ∧ IsFixedOverVariable (Z α) (x α))
    (hy : ∀ α, IsNonpositiveOnFixedPoints (y α) ∧ IsFixedOverVariable (Z α) (y α)) (hV : ∀ α, IsNonpositiveOnFixedPoints (V α) ∧ IsFixedOverVariable (Z α) (V α))
    (hSourceBarycenterCondition : ∀ α, IsNonpositiveOnFixedPoints (x α ⊞₂ V α)) (hTargetBarycenterCondition : ∀ α, IsNonpositiveOnFixedPoints (y α ⊞₂ V α)) (tendsto_of_approximation : ∀ α, IsReductionCompatible (V α) (x α) (y α)) :
    IsReductionCompatible (finsetBoxFold Finset.univ V) (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ y) := by
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_common_ray_shift_dist _ _ _) (by
    rw [← sum_eq_zero (s := univ) fun α _ ↦ tendsto_of_approximation α]
    exact tendsto_finsetSum univ fun α _ ↦ tendsto_common_ray_shift_dist (V α) (x α) (y α)) fun t ↦ ?_)
    (ray_dist_nonneg _ _ _)
  rw [box_smul_convolution_of_indep h hx hV hSourceBarycenterCondition t, box_smul_convolution_of_indep h hy hV hTargetBarycenterCondition t]
  exact dist_finset_box_fold_le_sum _ _ _

theorem relative_dist_box_indep {Δ Θ : Type} {Y : DigitSampleSpace → Δ} {Y' : DigitSampleSpace → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : IsNonpositiveOnFixedPoints V) (hV : IsFixedOverVariable Y V) (hOppositeFiltrations : IsFixedOverVariable Y' Ξ) (hx : IsFixedOverVariable Y' x) (hy : IsFixedOverVariable Y' y) :
    commonRayDistance (V ⊞₂ Ξ) x y = commonRayDistance Ξ x y := by
  have K := (fixed_over_variable_is_closed_cone (X := W.M.F) Y').1
  have hc := fun t {a b : W.M.F} (ha : IsFixedOverVariable Y' a) (hb : IsFixedOverVariable Y' b) ↦
    box_dist_assoc_of_indep h (hN.smul t) ((fixed_over_variable_is_closed_cone Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, IsFixedOverVariable Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz ↦ by
    rw [smul_box_distrib, cone_box_comm z, ← (hc t (K.smul t _ hOppositeFiltrations) hz).2, cone_box_comm (t • Ξ)]
  refine iInf_congr fun t ↦ ?_
  rw [key t x hx, key t y hy]
  exact (hc t (K.box _ hx _ (K.smul t _ hOppositeFiltrations)) (K.box _ hy _ (K.smul t _ hOppositeFiltrations))).1

end Products

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem truncation_sum_nonnegative_fixed {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) : IsNonpositiveOnFixedPoints (truncationSumFiltration W n E) ∧ IsFixedOverVariable E (truncationSumFiltration W n E) := by
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hE (indep_of_disjoint_coordinate_support (Z' := fun _ : DigitSampleSpace ↦ ()) (I' := ∅) hI
    (fun _ _ _ ↦ rfl) (disjoint_empty_right I))
  exact (truncation_complement_properties (D := D) hE hB).2.1

/-- Rowwise comparison with weighted digit models implies frame comparison with the models built from the carryless transformed rows. -/
theorem frame_equiv_of_rowwise_digit_models {E : σ → DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, IsDigitWeight p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, IsFixedOverVariable (windowLogLinearForm (g α) E) (x α))
    (h : ∀ α, IsReductionCompatible (truncationSumFiltration W (n + 1) (windowLogLinearForm (g α) E)) (x α) (weightedDigitFiltration D (n + 1) (γ α) (windowLogLinearForm (g α) E)))
    (hp : 3 ≤ p) :
    IsReductionCompatible (frameTruncationSum W (n + 1) E) (finsetBoxFold Finset.univ x)
      (finsetBoxFold Finset.univ fun α ↦ weightedDigitFiltration D (n + 1) (γ α) (carrylessFrameCombination (g α) E)) := by
  have hL := SameTruncationFibers.unitIntervalMeasure (same_truncation_fibers_of_unit_matrix E hg) hE
  have hRowUniform := (locally_uniform_pi_iff.1 hL).1
  have hShiftNonnegative := fun α ↦ IsReductionCompatible.zmodBaseDigit (hRowUniform α) hp (hγ α) (h α)
  have hA := convolution_equiv_of_coordinate_equiv (Z := fun α ↦ windowLogLinearForm (g α) E) (locally_uniform_pi_iff.1 hL).2
    (fun α ↦ ⟨by simpa only [zero_smul', box_zero_right] using (hShiftNonnegative α).1 0, hx α⟩) (fun α ↦ (⟨(weighted_digit_filtration_regular (D := D) (hγ α)).replication_bound _ (hRowUniform α),
    (weighted_digit_filtration_regular (D := D) (hγ α)).eqv.idempotent_fixes_image (hRowUniform α)⟩ : _ ∧ _))
    (fun α ↦ truncation_sum_nonnegative_fixed (hRowUniform α)) (fun α ↦ by simpa only [one_smul] using (hShiftNonnegative α).1 1)
    (fun α ↦ by simpa only [one_smul] using ((fun α ↦ IsReductionCompatible.zmodBaseDigit (D := D) (hRowUniform α) hp (hγ α) (ray_equiv_of_common_shift_eq (t := 0) rfl)) α).1 1) h
  rw [show (finsetBoxFold univ fun α ↦ truncationSumFiltration W (n + 1) (windowLogLinearForm (g α) E)) = frameTruncationSum W (n + 1) E from
    SameTruncationFibers.frame_truncation_sum (same_truncation_fibers_of_unit_matrix E hg) hE] at hA
  refine hA.trans ?_
  choose ρ hρ using fun α i ↦ let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ ↦ hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ univ ×ˢ range (n + 1), ρ x.1 x.2
  have mk : ∀ L : σ → DigitSampleSpace → ZMod (p ^ (n + 1)), SameTruncationFibers E L →
      ((finsetBoxFold univ fun α ↦ finsetBoxFold (range (n + 1)) fun i ↦
          D.specialFiberSingleDigitFiltration (γ α i) (zmodBaseDigit p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • finsetBoxFold (range (n + 1)) fun i ↦ kernelPartitionFiltration W (lowerFrameTruncation i E))) =
      finsetBoxFold univ fun α ↦ finsetBoxFold (range (n + 1)) fun i ↦
        D.specialFiberSingleDigitFiltration (γ α i) (zmodBaseDigit p i ∘ L α) ⊞₂ ϱ • kernelPartitionFiltration W (lowerFrameTruncation i E) := fun L hL ↦ by
    obtain ⟨𝒦, hCone⟩ := exists_digit_frame_flat D (SameTruncationFibers.unitIntervalMeasure hL hE)
    have h := hCone.flat
    have ha :=
      fun α i hi ↦ hCone.specialFiberSingleDigitFiltration (hγ α i) α i (mem_range.1 hi)
    have hF : ∀ i ∈ range (n + 1), kernelPartitionFiltration W (lowerFrameTruncation i E) ∈ 𝒦 := fun i hi ↦ by
      rw [← hL.lower_frame_full_eq_of_same_fibers (mem_range.1 hi).le]
      exact hCone.low (mem_range.1 hi).le
    simp [h.finset_box_fold_pointwise_box (ha _) fun i hi ↦ h.smul ϱ _ (hF i hi), ← smul_box_fold_finset]
    rw [h.finset_box_fold_pointwise_box (fun α _ ↦ h.finset_box_fold_mem_cone (ha α)) fun _ _ ↦ h.smul ϱ _ (h.finset_box_fold_mem_cone hF),
      finset_box_const_eq_card_smul, card_univ, mul_smul]
  have hu' := uniform_full_digit_tuple (SameTruncationFibers.unitIntervalMeasure (same_truncation_fibers_carryless_matrix E hg) hE)
  refine ray_equiv_of_common_shift_eq (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [frame_truncation_sum_eq_depth_sum hE]
  refine (mk _ (same_truncation_fibers_of_unit_matrix E hg)).trans ((finset_box_fold_congr_on fun α _ ↦ finset_box_fold_congr_on fun i hi ↦ ?_).trans
    (mk _ (same_truncation_fibers_carryless_matrix E hg)).symm)
  have hi' := mem_range.1 hi
  rw [digit_carryless_frame_combination (g α) E hi']
  obtain ⟨κ, hκ⟩ := exists_digit_carry_for_weighted_sum hi' (g α)
  have hind : Indep (linearCombinationAtDigit i (g α) E) (lowerFrameTruncation i E) :=
    indep_of_disjoint_uniform_coordinates (uniform_full_digit_tuple hE) (fun b ↦ (b.2 : ℕ) = i)
      (fun ω ω' h ↦ sum_congr rfl fun β _ ↦ congrArg (_ * ·) (h (β, ⟨i, hi'⟩) rfl))
      (fun ω ω' h ↦ funext fun β ↦
        (truncation_eq_iff_digits_eq hi'.le _ _).2 fun k hk ↦ h (β, ⟨k, by omega⟩) (by simp only
                                                                                       omega))
  rw [show zmodBaseDigit p i ∘ windowLogLinearForm (g α) E = fun ω ↦ linearCombinationAtDigit i (g α) E ω + κ (lowerFrameTruncation i E ω) from
    funext fun ω ↦ hκ fun β ↦ E β ω]
  exact box_shift_eq_of_le_scaled_partition (D.eqv _ (hγ α i)) (SingleDigitFiltrationSystem.le_scaled_partition_of_weight_le D (hγ α i) ((fun α i hi μ hμ ↦ (hρ α i μ hμ).trans
      (single_le_sum (f := fun x ↦ ρ x.1 x.2) (a := (α, i)) (fun _ _ ↦ zero_le)
        (mem_product.2 ⟨mem_univ α, hi⟩))) α i hi)) (by
    rw [← digit_carryless_frame_combination (g α) E hi']
    exact (locally_uniform_pi_iff.1 hu').1 (α, ⟨i, hi'⟩)) hind κ
end

section
open MetricCone
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem forall_mem_projective_image {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (primePointEmbedding (K := PrimeFieldClosure p) p), P (Function.invFun (primePointEmbedding p) w) := by
  simp_all

theorem fiber_congr_on_finset (h : ∀ v ∈ C, z v = z' v) (s) : realPlaceFourierKernel p C z s = realPlaceFourierKernel p C z' s :=
  projective_conv_congr_nodes p _ _ _ _ (forall_mem_projective_image h)


theorem plane_convolution_empty (z : OnePoint (ZMod p) → M.F) (s) : realPlaceFourierKernel p ∅ z s = 0 :=
  (projective_conv_congr_nodes p _ _ (fun _ ↦ 0) _ (by simp)).trans (projective_conv_zero p _ _)

theorem plane_convolution_eq_of_single_support {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    realPlaceFourierKernel p C z s = z a := by
  rw [realPlaceFourierKernel, projective_conv_eq_of_zero_extension p _ _ (singleton_subset_iff.2 (mem_map_of_mem _ ha)),
    projective_conv_singleton, invFun_prime_field_point_apply]
  simp_all

/-- Projective convolution preserves compatibility with an opposite pair and adds the individual pairings against its first component. -/
private theorem plane_convolution_pairing_of_opposite {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') {N : Finset (OnePoint (PrimeFieldClosure p))}
    {y : OnePoint (PrimeFieldClosure p) → M.F} (hy : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration n n' (y v)) t :
    ValuedFiltration.IsSplitAlongFiltration n n' (projectiveConv p N y t) ∧ conePairing (projectiveConv p N y t) n = ∑ v ∈ N, conePairing (y v) n := by
  have e :=
    sum_eq_zero fun v statusFlagWeight ↦ (hn.is_split_along_iff_pairing_sum_zero _).1 (hy v statusFlagWeight)
  rw [sum_add_distrib] at e
  have := pairing_sum_nonpos_of_box_eq_zero hn (projectiveConv p N y t)
  have := sum_pairing_le_projective_conv p N y t n
  have := sum_pairing_le_projective_conv p N y t n'
  exact ⟨(hn.is_split_along_iff_pairing_sum_zero _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ C, ValuedFiltration.IsSplitAlongFiltration n n' (z v))
include hn hk

theorem plane_convolution_compatible (s) : ValuedFiltration.IsSplitAlongFiltration n n' (realPlaceFourierKernel p C z s) :=
  (plane_convolution_pairing_of_opposite hn (forall_mem_projective_image hk) _).1

theorem plane_convolution_shift (c : ℝ≥0) (s) :
    realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ c • n) s = realPlaceFourierKernel p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := forall_mem_projective_image hk
  set N := C.map (primePointEmbedding (K := PrimeFieldClosure p) p)
  set y : OnePoint (PrimeFieldClosure p) → M.F := fun w ↦ z (Function.invFun (primePointEmbedding p) w)
  set η := constantLift (PolynomialFiltrations.IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      conePairing ((complexPlaceFourierKernel p N y).evaluationFiber t) (η.evaluationFiber t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, conePairing (y v) n := by
    rw [eval_projective_support_eq_section, eval_const_filtration, cone_pairing_smul_right, (plane_convolution_pairing_of_opposite hn hy t).2]
  have hlim := tendsto_eval_inner_cofinite (complexPlaceFourierKernel p N y) η
  simp only [hip] at hlim
  show projectiveConv p N (fun w ↦ y w ⊞₂ c • n) (primePointEmbedding p s) = projectiveConv p N y (primePointEmbedding p s) ⊞₂ _
  rw [← eval_projective_support_eq_section, projective_support_box_common_direction p N y hn hy (fun _ ↦ c), sum_const, card_map, nsmul_eq_mul,
    eval_box_of_inner_le _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, eval_projective_support_eq_section, eval_const_filtration]

theorem pairing_plane_convolution_of_compatible (s) : conePairing n (realPlaceFourierKernel p C z s) = ∑ v ∈ C, conePairing n (z v) := by
  simpa [realPlaceFourierKernel, cone_pairing_comm n] using
    (plane_convolution_pairing_of_opposite hn (forall_mem_projective_image hk) (primePointEmbedding p s)).2
end

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]

private theorem standard_projective_vector_ne_zero v : projectiveLineVector p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [projectiveLineVector, e] using congrArg (fun f : DigitVector p ↦ (f 0, f 1)) h

private theorem projective_line_eval_standard_pair v : projectiveLinearDigit (constraintProjection p (.refl ℕ) (e p 0))
    (constraintProjection p (.refl ℕ) (e p 1)) v = constraintProjection p (.refl ℕ) (projectiveLineVector p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [projectiveLinearDigit, projectiveLineVector, hom_eval_add, digit_linear_form_smul]

omit [W.IsDense] in
/-- One renaming simultaneously identifies all admissibly weighted filtrations of a uniform digit pair with those of the standard projective plane. -/
private theorem exists_translate_of_digit_plane (D : SingleDigitFiltrationSystem W) {a b : DigitSampleSpace → ZMod p} (h : IsLocallyUniform (commonRefinement a b)) :
    ∃ g : DigitRenamingGroup, ∀ γ, IsDigitWeight p γ → ∀ v, D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit a b v) =
      g • (D.B (.refl ℕ)).F γ (projectiveLineVector p (e p 0) (e p 1) v) := by
  have h0 := joint_uniform_of_independent_vectors (ι := .refl ℕ) (linearIndependent_digit_basis_pair (p := p))
  obtain ⟨g, ha, hb⟩ :=
    exists_rename_pair_of_same_law h0.1 h.1 (same_law_of_locally_uniform h0 h)
  refine ⟨g, fun γ hγ v ↦ ?_⟩
  rw [D.link _ _ _ hγ (standard_projective_vector_ne_zero v),
    D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero (standard_projective_vector_ne_zero v)), ← projective_line_eval_standard_pair v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem negligible_in_single_digit_model (D : SingleDigitFiltrationSystem W) {u : W.M.F} (hu : IsGloballyDigitFixed u) :
    (D.B (.refl ℕ)).IsDigitOrthogonal u := by
  refine (D.B _).digit_orthogonal_of_pairing_nonneg (fun d hd ↦ ?_) fun φ hφ ↦ ?_
  · have hf := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) hd
    rw [D.link _ 1 d isDigitWeight_one hd, cone_pairing_comm, ((D.is_equivariant_replication_family isDigitWeight_one).replication_bound _ hf).pairing_invariant_eq_zero
      (((D.eqv 1 isDigitWeight_one).idempotent_fixes_image hf).finite_support_of_local_fixedness hf.1) hu]
  · obtain ⟨n, hn⟩ := (eventually_dual_supported_range hφ).exists
    rw [show (D.B _).H 1 φ = finiteHyperplaneFiltration W (.refl ℕ) (range n) φ from
      D.H_one_eq_initial_kernel_box_complement _ φ n (dual_supported_range_iff_tail_zero.1 hn) hφ.1, cone_pairing_comm,
      (hyperplane_realization_replication_bound _ φ).pairing_invariant_eq_zero ⟨_, finite_hyperplane_filtration_supported _ φ⟩ hu]

section FiniteGradedFamilyFiltration

variable (D : SingleDigitFiltrationSystem W) {e e' : DigitSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : IsLocallyUniform (commonRefinement e e')) (hγ : IsDigitWeight p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

/-- The squared norm of a single digit projective convolution is the integral of the projective weight function. -/
theorem plane_digit_norm_sq_integral : radialNorm (realPlaceFourierKernel p C (fun v ↦ D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s) ^ 2 =
    ∫ μ, (exists_fiber_norm_density C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_translate_of_digit_plane D he
  simp [hg γ hγ, ← smul_fiber_eq_fiber_smul]
  rw [← cone_pairing_self, pairing_smul_eq, cone_pairing_self, ← D.model_measure_eq (.refl ℕ)]
  exact (exists_fiber_norm_density C).choose_spec.2.2 _ _ _ _ linearIndependent_digit_basis_pair γ hγ s

/-- Projective convolution of single digit filtrations is additive in weights with disjoint pointwise supports. -/
theorem plane_convolution_add_disjoint_weights (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    realPlaceFourierKernel p C (fun v ↦ D.specialFiberSingleDigitFiltration (γ + γ') (projectiveLinearDigit e e' v)) s =
      realPlaceFourierKernel p C (fun v ↦ D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s ⊞₂
        realPlaceFourierKernel p C (fun v ↦ D.specialFiberSingleDigitFiltration γ' (projectiveLinearDigit e e' v)) s := by
  obtain ⟨g, hg⟩ := exists_translate_of_digit_plane D he
  simp [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← smul_fiber_eq_fiber_smul]
  rw [(D.B _).fiber_projective_add_of_disjoint linearIndependent_digit_basis_pair hγ hγ' h0, smul_box_eq]

theorem plane_digit_convolution_nonnegative : IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (fun v ↦ D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := exists_translate_of_digit_plane D he
  simp [hg γ hγ, ← smul_fiber_eq_fiber_smul]
  refine IsNonpositiveOnFixedPoints.g (fun u hu ↦ ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [plane_convolution_empty, cone_pairing_zero_left]
  have h := ((D.B _).fiber_line_box_eq_box_fibers linearIndependent_digit_basis_pair hγ C (fun v ↦ if v = a then u else 0)
    (fun v _ ↦ by split_ifs
                  exacts [negligible_in_single_digit_model D hu, (D.B _).is_fiber_cone_digit_orthogonal.cone.zero]) s).2
  rw [plane_convolution_eq_of_single_support hC (fun v _ statusFlagWeight ↦ ite_eq_right_iff.2 fun h ↦ absurd h statusFlagWeight),
    ite_eq_left_iff.2 fun h ↦ absurd rfl h] at h
  simp_all

omit [W.IsDense] in
theorem projective_digit_filtration_fixed (v : OnePoint (ZMod p)) : IsFixedOverVariable (commonRefinement e e') (D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) :=
  ((D.eqv γ hγ).idempotent_fixes_image ((projective_pair_uniform_and_equivalent he v).1.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h ↦ congrArg Prod.fst ((projective_pair_uniform_and_equivalent he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem plane_digit_convolution_fixed : IsFixedOverVariable (commonRefinement e e') (realPlaceFourierKernel p C (fun v ↦ D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s) :=
  (is_fiber_cone_variable_fixed (commonRefinement e e')).fib C _ s fun v _ ↦ projective_digit_filtration_fixed D he hγ v

theorem single_digit_box_projective_basis :
    D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' s) ⊞₂ D.specialFiberSingleDigitFiltration γ (projectiveComplementDigit e e' s) = D.specialFiberSingleDigitFiltration γ e ⊞₂ D.specialFiberSingleDigitFiltration γ e' := by
  obtain ⟨g, hg⟩ := exists_translate_of_digit_plane D he
  have statusFlagWeight := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact cone_box_comm _ _
  | coe t =>
    have h₀ := (funext fun ω ↦ by simp [projectiveLinearDigit] :
      projectiveLinearDigit e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ statusFlagWeight ((0 : ZMod p) : OnePoint (ZMod p))
    rw [statusFlagWeight, show D.specialFiberSingleDigitFiltration γ (projectiveComplementDigit e e' (t : OnePoint (ZMod p))) = _ from statusFlagWeight OnePoint.infty, h₀,
      show D.specialFiberSingleDigitFiltration γ e' = _ from statusFlagWeight OnePoint.infty, ← smul_box_eq, ← smul_box_eq]
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    simp only [projectiveLineVector]
    rw [← (D.B _).F_smul_vector_of_ne_zero hγ ht (DigitFiltrations.e p 1), (D.B _).vector_basis_shear_box hγ (LinearIndependent.pair_iff.2 fun a b hab ↦ by
        simpa [ht] using LinearIndependent.pair_iff.1 (linearIndependent_digit_basis_pair (p := p)) a (b * t)
          (by rwa [mul_smul])), zero_smul, add_zero]

end FiniteGradedFamilyFiltration

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem IsDigitFrameFlat.weighted_digit_pair_mem_flat {D : SingleDigitFiltrationSystem W} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : IsDigitFrameFlat D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i)) :
    DigitFiltrations.weightedDigitFiltration D n γ E₁ ∈ 𝒦 ∧ DigitFiltrations.weightedDigitFiltration D n γ E₂ ∈ 𝒦 :=
  ⟨h.weightedDigitFiltration hγ 0, h.weightedDigitFiltration hγ 1⟩

/-- Returns the shear matrix for a finite projective direction and the swap matrix at infinity. -/
def projectiveFrameMatrix (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

/-- Applies the first projective frame row to a pair of prime power inputs one digit at a time. -/
def carrylessProjectiveLine (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : DigitSampleSpace → ZMod (p ^ n) :=
  carrylessFrameCombination (projectiveFrameMatrix _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem projective_frame_matrix_is_unit (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (projectiveFrameMatrix R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [projectiveFrameMatrix]

omit [Fact p.Prime] in
theorem projective_frame_matrix_rows {R : Type} [CommRing R] (E₁ E₂ : DigitSampleSpace → R) (s : OnePoint (ZMod p)) :
    windowLogLinearForm (projectiveFrameMatrix R s 0) ![E₁, E₂] = projectiveLinearDigit E₁ E₂ s ∧
      windowLogLinearForm (projectiveFrameMatrix R s 1) ![E₁, E₂] = projectiveComplementDigit E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [windowLogLinearForm, projectiveFrameMatrix, projectiveLinearDigit, projectiveComplementDigit]

variable (E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem digit_carryless_projective_line {i : ℕ} (hi : i < n + 1) :
    zmodBaseDigit p i ∘ carrylessProjectiveLine E₁ E₂ s = projectiveLinearDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) s := by
  rw [carrylessProjectiveLine, digit_carryless_frame_combination _ _ hi]
  funext ω
  cases s <;> simp [linearCombinationAtDigit, windowLogLinearForm, projectiveFrameMatrix, projectiveLinearDigit, zero_digit_eq_cast_hom]
  left
  rw [cast_eq_val, cast_eq_val, val_natCast, Nat.mod_eq_of_lt, natCast_zmod_val]
  exact (val_lt _).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem digit_projective_complement (i : ℕ) :
    zmodBaseDigit p i ∘ projectiveComplementDigit E₁ E₂ s = projectiveComplementDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) s := by
  cases s <;> rfl

private theorem carryless_second_row_eq_complement : carrylessFrameCombination (projectiveFrameMatrix _ s 1) ![E₁, E₂] = projectiveComplementDigit E₁ E₂ s := by
  funext ω
  refine (bijective_prime_power_digit_expansion (p := p) (n + 1)).1 (funext fun k ↦ ?_)
  have h := congrFun (digit_carryless_frame_combination (projectiveFrameMatrix _ s 1) ![E₁, E₂] k.2) ω
  simp at h ⊢
  rw [h]
  cases s <;> simp [linearCombinationAtDigit, windowLogLinearForm, projectiveFrameMatrix, projectiveComplementDigit, zero_digit_eq_cast_hom]

theorem projective_frame_same_truncation_fibers : SameTruncationFibers ![E₁, E₂] ![carrylessProjectiveLine E₁ E₂ s, projectiveComplementDigit E₁ E₂ s] := by
  convert same_truncation_fibers_carryless_matrix ![E₁, E₂] (projective_frame_matrix_is_unit _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (carryless_second_row_eq_complement E₁ E₂ s).symm]

variable {E₁ E₂} {D : SingleDigitFiltrationSystem W} (hE : IsLocallyUniform (commonRefinement E₁ E₂))

include hE

theorem carryless_projective_pair_uniform : IsLocallyUniform (commonRefinement (carrylessProjectiveLine E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) :=
  uniform_pair_of_uniform_frame.1 ((projective_frame_same_truncation_fibers E₁ E₂ s).unitIntervalMeasure (uniform_pair_of_uniform_frame.2 hE))

theorem joint_uniform_digit_pair {i : ℕ} (hi : i < n + 1) : IsLocallyUniform (commonRefinement (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂)) :=
  (uniform_full_digit_tuple (uniform_pair_of_uniform_frame.2 hE)).comp (equal_fiber_sizes_of_surjective_add_hom
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) ↦ ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) ↦ ZMod p) (1, ⟨i, hi⟩)))
    fun hCompatXY ↦ ⟨fun a ↦ if a.1 = 0 then hCompatXY.1 else hCompatXY.2, by simp⟩)

/-- Two relatively modeled projective components convolve to a filtration modeled by the corresponding weighted carryless pair. -/
theorem projective_pair_equiv_carryless (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
    (hγ' : ∀ i, IsDigitWeight p (γ' i)) {x y : W.M.F} (hx : IsFixedOverVariable (projectiveLinearDigit E₁ E₂ s) x)
    (hy : IsFixedOverVariable (projectiveComplementDigit E₁ E₂ s) y)
    (hParallelToFirstPair : IsReductionCompatible (truncationSumFiltration W _ (projectiveLinearDigit E₁ E₂ s)) x (weightedDigitFiltration D _ γ (projectiveLinearDigit E₁ E₂ s)))
    (ny : IsReductionCompatible (truncationSumFiltration W _ (projectiveComplementDigit E₁ E₂ s)) y (weightedDigitFiltration D _ γ' (projectiveComplementDigit E₁ E₂ s))) :
    IsReductionCompatible (frameTruncationSum W _ ![E₁, E₂]) (x ⊞₂ y)
      (weightedDigitFiltration D _ γ (carrylessProjectiveLine E₁ E₂ s) ⊞₂ weightedDigitFiltration D _ γ' (projectiveComplementDigit E₁ E₂ s)) := by
  have hl := projective_frame_matrix_rows E₁ E₂ s
  simpa only [fin_two_filtration_convolution, Matrix.cons_val_zero, Matrix.cons_val_one, carryless_second_row_eq_complement, carrylessProjectiveLine] using frame_equiv_of_rowwise_digit_models (D := D) (uniform_pair_of_uniform_frame.2 hE)
      (projective_frame_matrix_is_unit _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ hParallelToFirstPair, hl.2 ▸ ny⟩) hp

/-- Replacing a uniform pair by its carryless projective basis preserves the convolution of their identically weighted digit filtrations. -/
theorem weighted_digits_box_projective_basis {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsDigitWeight p (δ i)) :
    weightedDigitFiltration D _ δ (carrylessProjectiveLine E₁ E₂ s) ⊞₂ weightedDigitFiltration D _ δ (projectiveComplementDigit E₁ E₂ s) =
      weightedDigitFiltration D _ δ E₁ ⊞₂ weightedDigitFiltration D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 hE)
  obtain ⟨K₂, h₂⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 (carryless_projective_pair_uniform s hE))
  have hb {F K} (h : IsDigitFrameFlat D F K) (a : Fin 2) (i) (hi : i ∈ range (n + 1)) := h.specialFiberSingleDigitFiltration (hδ i) a i (mem_range.1 hi)
  refine (h₂.flat.finset_box_fold_pointwise_box (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((finset_box_fold_congr_on fun i hi ↦ ?_).trans (h₁.flat.finset_box_fold_pointwise_box (hb h₁ 0) (hb h₁ 1)))
  simp 
  rw [digit_carryless_projective_line E₁ E₂ s (mem_range.1 hi), digit_projective_complement]
  exact single_digit_box_projective_basis D (joint_uniform_digit_pair hE (mem_range.1 hi)) (hδ i) s

end Frames
end

section
open MetricCone
variable {p : ℕ} [Fact p.Prime]

/-- Relative equivalence bounds the projective convolution norm and yields equivalence at equality when the index set has three points and omits the evaluation point. -/
theorem plane_norm_le_and_equiv_of_eq {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {Ξ oppositeFiltration : M.F} (hOppositeFiltrations : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (y v)) (h : ∀ v ∈ C, IsReductionCompatible Ξ (x v) (y v)) (s) :
    radialNorm (realPlaceFourierKernel p C x s) ≤ radialNorm (realPlaceFourierKernel p C y s) ∧
      (radialNorm (realPlaceFourierKernel p C y s) ≤ radialNorm (realPlaceFourierKernel p C x s) → 3 ≤ C.card → s ∉ C →
        IsReductionCompatible Ξ (realPlaceFourierKernel p C x s) (realPlaceFourierKernel p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := exists_extension_preserving_plane_conv Ξ
  have hgx :=
    fiber_congr_on_finset (fun v statusFlagWeight ↦ dist_eq_zero.mp ((ray_dist_eq_transport_dist hd _ _).symm.trans (h v statusFlagWeight))) s
  have hfy := hcomm C y s (pairing_plane_convolution_of_compatible hOppositeFiltrations hy s).le
  have hny : radialNorm (realPlaceFourierKernel p C (fun v ↦ d.actOnFiltration2 (x v)) s) = radialNorm (realPlaceFourierKernel p C y s) := by
    rw [hgx, ← hfy, RankPreservingSubspaceMorphism.morphism_filtration_norm]
  refine ⟨(norm_conv_le_norm_conv_map p _ _ _ d _).trans hny.le, fun heq h3 hs ↦ ?_⟩
  have hfx : d.actOnFiltration2 (realPlaceFourierKernel p C x s) = realPlaceFourierKernel p C (fun v ↦ d.actOnFiltration2 (x v)) s :=
    section_reduction_eq_of_norm_le p _ _ d (by simp_all) (by simp_all) (hny.le.trans heq)
  unfold IsReductionCompatible
  rw [ray_dist_eq_transport_dist hd, hfx, hgx, ← hfy, dist_self]
end

section
namespace DigitFrameOperations

section Flat

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

/-- A finite filtration family is flat when all its terms lie in a common filtration flat. -/
def IsContainedInFiltrationFlat (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, IsFlatSubcone 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem finset_box_fold_empty (u : σ → X) : finsetBoxFold ∅ u = 0 := by
  simp

theorem finset_box_fold_singleton (a : σ) (u : σ → X) : finsetBoxFold {a} u = u a := by
  simp

theorem finset_box_fold_congr_on (h : ∀ i ∈ s, u i = v i) : finsetBoxFold s u = finsetBoxFold s v :=
  congrArg (List.foldr box 0) (List.map_congr_left fun i hi ↦ h i (mem_toList.1 hi))

theorem IsContainedInFiltrationFlat.mono (h : IsContainedInFiltrationFlat s u) (ht : t ⊆ s) : IsContainedInFiltrationFlat t u := by
  grind [IsContainedInFiltrationFlat]

theorem IsContainedInFiltrationFlat.insert_min_preserves_threshold_weights [DecidableEq σ] {a : σ} (h : IsContainedInFiltrationFlat (insert a s) u) (ha : a ∉ s) :
    finsetBoxFold (insert a s) u = u a ⊞₂ finsetBoxFold s u := by
  obtain ⟨_, hK, hu⟩ := h
  exact finset_box_fold_insert_of_mem_cone hK ha hu

theorem IsContainedInFiltrationFlat.erase [DecidableEq σ] {a : σ} (h : IsContainedInFiltrationFlat s u) (ha : a ∈ s) :
    finsetBoxFold s u = u a ⊞₂ finsetBoxFold (s.erase a) u := by
  have hs := insert_erase ha
  rw [← IsContainedInFiltrationFlat.insert_min_preserves_threshold_weights (hs.symm ▸ h) (notMem_erase a s), hs]

theorem IsContainedInFiltrationFlat.convolution_erase_two [DecidableEq σ] {a b : σ} (h : IsContainedInFiltrationFlat s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : finsetBoxFold s u = (u a ⊞₂ u b) ⊞₂ finsetBoxFold ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.box_assoc_on_compatible_points (hu a ha) (hu b hb) (IsBoxCone.finsetBoxFold ⟨hK.zero, hK.smul, hK.box⟩ fun i hi ↦
    hu i (mem_of_mem_erase (mem_of_mem_erase hi)))).symm

theorem IsContainedInFiltrationFlat.map {s : Finset τ} (e : τ ↪ σ) (h : IsContainedInFiltrationFlat (s.map e) u) :
    finsetBoxFold (s.map e) u = finsetBoxFold s (u ∘ e) :=
  let ⟨_, hK, hu⟩ := h
  hK.finset_box_map_embedding e fun i hi ↦ hu _ (mem_map_of_mem e hi)


theorem finset_box_fold_eq_of_unique_nonzero [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    finsetBoxFold s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i ↦ if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [finsetBoxFold, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    aesop

end Flat

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {σ Γ : Type} {Z : σ → DigitSampleSpace → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem replication_bound_zero : IsNonpositiveOnFixedPoints (0 : W.M.F) := by simp [IsNonpositiveOnFixedPoints]

/-- This predicate requires both filtrations and their convolution to be nonnegative and both filtrations to be fixed by the given input. -/
structure IsFixedNonnegativePair (E : DigitSampleSpace → Γ) (x x' : W.M.F) : Prop where
  replication_bound : IsNonpositiveOnFixedPoints x
  second_nonnegative : IsNonpositiveOnFixedPoints x'
  box : IsNonpositiveOnFixedPoints (x ⊞₂ x')
  fix : IsFixedOverVariable E x
  fix' : IsFixedOverVariable E x'

theorem IsFixedNonnegativePair.symm {E : DigitSampleSpace → Γ} {x x' : W.M.F} (h : IsFixedNonnegativePair E x x') : IsFixedNonnegativePair E x' x :=
  ⟨h.second_nonnegative, h.replication_bound, cone_box_comm x x' ▸ h.box, h.fix', h.fix⟩

theorem fixed_nonnegative_pair_zero {E : DigitSampleSpace → Γ} {x : W.M.F} (h : IsNonpositiveOnFixedPoints x) (hx : IsFixedOverVariable E x) : IsFixedNonnegativePair E x 0 :=
  ⟨h, replication_bound_zero, by simp_all, hx, fun g _ ↦ digit_smul_zero g⟩

theorem fixed_nonnegative_pair_self {E : DigitSampleSpace → Γ} {x : W.M.F} (h : IsNonpositiveOnFixedPoints x) (hx : IsFixedOverVariable E x) : IsFixedNonnegativePair E x x := by
  refine ⟨h, h, fun p hp ↦ ?_, hx, hx⟩
  rw [← one_smul NNReal x, smul_box_smul_same, one_add_one_eq_two, cone_pairing_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem exists_flat_of_indep_fixed_family (integerNodeProjectiveConv : IsIndependentDigitFamily fun i : s => Z i)
    (hx : ∀ i ∈ s, IsNonpositiveOnFixedPoints (x i) ∧ IsFixedOverVariable (Z i) (x i)) : IsContainedInFiltrationFlat s x := by
  obtain ⟨C, hC, hmem, -⟩ := exists_flat_cone_of_indep_family integerNodeProjectiveConv (x := fun i : s ↦ x i) fun i ↦ hx i i.2
  exact ⟨C, hC, fun i hi ↦ hmem ⟨i, hi⟩⟩

private theorem indep_coord_of_not_mem_subfamily [DecidableEq σ] {Z : σ → DigitSampleSpace → Γ} {s t : Finset σ} {a : σ}
    (integerNodeProjectiveConv : IsIndependentDigitFamily fun i : s ↦ Z i) (scalarExtensionGaloisAction : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) ↦ Z i ω) := by
  obtain ⟨g, I, hI, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have e : ∀ {Δ : Type} (Y : DigitSampleSpace → Δ), renameDigits g⁻¹ (renameDigits g Y) = Y := fun Y ↦ by
    simpa using rename_digits_mul_inv_cancel g⁻¹ Y
  have h := (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport ⟨a, ha⟩) (Z' := renameDigits g fun ω (i : t) ↦ Z i ω)
    (I' := t.attach.biUnion fun i ↦ I ⟨i, scalarExtensionGaloisAction i.2⟩) (fun x y hxy ↦ funext fun i ↦
      hRenamedCoordinateSupport ⟨i, scalarExtensionGaloisAction i.2⟩ fun n hn ↦ hxy n (by
        grind))
    ((disjoint_biUnion_right _ _ _).2 fun i _ ↦ hI fun h ↦ hat (by
      simp_all))).renameDigits g⁻¹
  simp_all

omit [W.IsDense] in
private theorem convolution_fixed_by_joint_input {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, IsFixedOverVariable (Z i) (x i)) :
    IsFixedOverVariable (fun ω (i : t) ↦ Z i ω) (finsetBoxFold t x) := fun g hg ↦ by
  rw [smul_finset_box_fold]
  exact finset_box_fold_congr_on fun i hi ↦ hx i hi g (funext fun ω ↦ congrFun (congrFun hg ω) ⟨i, hi⟩)

/-- Independent compatible pairs give a nonnegative convolution, coordinatewise pairing sums, and coordinatewise convolution of the pairs. -/
theorem indep_convolution_pairing_and_box (integerNodeProjectiveConv : IsIndependentDigitFamily fun i : s => Z i) (hx : ∀ i ∈ s, IsFixedNonnegativePair (Z i) (x i) (x' i)) :
    IsNonpositiveOnFixedPoints (finsetBoxFold s x) ∧ conePairing (finsetBoxFold s x) (finsetBoxFold s x') = ∑ i ∈ s, conePairing (x i) (x' i) ∧
      finsetBoxFold s x ⊞₂ finsetBoxFold s x' = finsetBoxFold s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, IsNonpositiveOnFixedPoints (y i) ∧ IsFixedOverVariable (Z i) (y i)) ↦
    exists_flat_of_indep_fixed_family integerNodeProjectiveConv hy
  have F₁ := F x fun i hi ↦ ⟨(hx i hi).replication_bound, (hx i hi).fix⟩
  have F₂ := F x' fun i hi ↦ ⟨(hx i hi).second_nonnegative, (hx i hi).fix'⟩
  have F₃ := F (fun i ↦ x i ⊞₂ x' i) fun i hi ↦ ⟨(hx i hi).box, fun g hg ↦ by
    rw [smul_box_eq, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, IsNonpositiveOnFixedPoints (finsetBoxFold t x) ∧ conePairing (finsetBoxFold t x) (finsetBoxFold t x') = ∑ i ∈ t, conePairing (x i) (x' i) ∧
      finsetBoxFold t x ⊞₂ finsetBoxFold t x' = finsetBoxFold t fun i ↦ x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using replication_bound_zero (W := W)
  | insert a t hat ih =>
    intro hsub
    have scalarExtensionGaloisAction := (subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (mem_insert_self a t))
    obtain ⟨hTorsionOrPointwiseSum, hip, hConvolutionClosed⟩ := ih scalarExtensionGaloisAction
    have hind := indep_coord_of_not_mem_subfamily integerNodeProjectiveConv scalarExtensionGaloisAction (hsub (mem_insert_self a t)) hat
    have hfix := convolution_fixed_by_joint_input (Z := Z) fun i hi ↦ (hx i (scalarExtensionGaloisAction hi)).fix
    obtain ⟨-, hInsertPairingSplit, hInsertBoxSplit⟩ := box_product_identities_of_indep hind h₁ h₂ h₃ h₄ h₅ hfix
      (convolution_fixed_by_joint_input (Z := Z) fun i hi ↦ (hx i (scalarExtensionGaloisAction hi)).fix')
    rw [(F₁.mono hsub).insert_min_preserves_threshold_weights hat, (F₂.mono hsub).insert_min_preserves_threshold_weights hat, (F₃.mono hsub).insert_min_preserves_threshold_weights hat,
      sum_insert hat, hInsertPairingSplit, hInsertBoxSplit, hip, hConvolutionClosed]
    exact ⟨(invariant_part_box_of_indep hind h₁ h₄ hfix).2 hTorsionOrPointwiseSum, rfl, rfl⟩

/-- Pairing with a compatible term at one coordinate uses only that coordinate, and convolving with it updates only that coordinate. -/
theorem pairing_and_box_convolution_at_mem [DecidableEq σ] (integerNodeProjectiveConv : IsIndependentDigitFamily fun i : s => Z i)
    (hx : ∀ i ∈ s, IsNonpositiveOnFixedPoints (x i) ∧ IsFixedOverVariable (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : IsFixedNonnegativePair (Z a) (x a) y) : conePairing (finsetBoxFold s x) y = conePairing (x a) y ∧
      finsetBoxFold s x ⊞₂ y = finsetBoxFold s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, hConvolutionClosed⟩ := indep_convolution_pairing_and_box integerNodeProjectiveConv (x' := fun i ↦ if i = a then y else 0) fun i hi ↦ by
    by_cases h : i = a
    · subst h
      simpa
    · simpa [h] using fixed_nonnegative_pair_zero (E := Z i) (hx i hi).1 (hx i hi).2
  rw [finset_box_fold_eq_of_unique_nonzero ha y] at hip hConvolutionClosed
  refine ⟨hip.trans ?_, hConvolutionClosed.trans ?_⟩
  · simp [apply_ite, ha]
  · congr 1
    aesop

end DigitFrameOperations
end

section
open DigitCombination NNReal Fin DigitFrameOperations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {η l : ℝ}

theorem window_indicator_eq_zero_or_one (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 :=
  Set.indicator_eq_zero_or_self ..

theorem complement_indicator_admissible (η l : ℝ) : IsDigitWeight p (1 - windowIndicator η l) :=
  isDigitWeight_one.subtractProfiles (@isDigitWeight_windowIndicator p _ η l).1

omit [Fact p.Prime] in
theorem IsDigitWeight.isLeftConst_ite_le {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : IsDigitWeight p γ) (c : Prop) [Decidable c] :
    IsDigitWeight p (if c then γ else 0) := by
  split
  · assumption
  · exact .const 0

variable [W.IsDense]

theorem weighted_digits_single_weight {n k : ℕ} (hk : k < n) {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform L) (γ : ℝ → ℝ≥0) :
    weightedDigitFiltration D n (fun i => if i = k then γ else 0) L = D.specialFiberSingleDigitFiltration γ (zmodBaseDigit p k ∘ L) := by
  refine Eq.trans (finset_box_fold_congr_on ?_) $ finset_box_fold_eq_of_unique_nonzero (mem_range.mpr hk) _
  intro i hi
  dsimp
  split_ifs with h
  · simp_all
  · exact D.inducedConstruction $ uniform_digit_of_lt_length hL $ mem_range.mp hi

end

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ}
private theorem dist_sq_box_opposite_shift {n n' a b : W.M.F} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.FlatLocus n n' a) (hb : MetricCone.FlatLocus n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + radialNorm n ^ 2 + 2 * (conePairing n a - conePairing n b) := by
  rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box, cone_pairing_comm (a ⊞₂ n) b, FlatLocus.pairing_sum_le_pairing_box h ha hb, cone_pairing_comm b a,
    cone_pairing_comm b n, cone_pairing_comm a n]
  ring

private theorem admissible_window_at_each_digit (_ : ℕ) : IsDigitWeight p (windowIndicator η l) :=
  isDigitWeight_windowIndicator η l
private theorem admissible_complement_at_each_digit (_ : ℕ) : IsDigitWeight p (1 - windowIndicator η l) :=
  complement_indicator_admissible η l
variable (D η l) in
/-- The complementary window and the window convolve to the full filtration and have zero pairing. -/
private theorem complement_box_window_eq_full_and_orth {j : ℕ} {L : DigitSampleSpace → ZMod (p ^ j)} (hL : IsLocallyUniform L) :
    complementWindowFiltration D η l j L ⊞₂ windowDigitFiltration D η l j L = kernelPartitionFiltration W L ∧ conePairing (complementWindowFiltration D η l j L) (windowDigitFiltration D η l j L) = 0 := by
  have hWitnessSideConditions := window_indicator_eq_zero_or_one η l
  have hs := weighted_digits_add_smul_pairing (D := D) (@admissible_complement_at_each_digit _ _ η l) (@admissible_window_at_each_digit _ _ η l) 1 hL
  rw [complementWindowFiltration, windowDigitFiltration, ← hs.1, hs.2.2, ← weighted_digits_one_eq_full hL]
  constructor
  · congr 1
    funext i μ
    rcases hWitnessSideConditions μ with h0 | h0 <;> simp [h0]
  · exact sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (ae_of_all _ fun μ ↦ by
      rcases hWitnessSideConditions μ with h0 | h0 <;> simp [h0])
variable {n : ℕ} {E E' : DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsLocallyUniform (commonRefinement E E'))
/-- Adds the digits of two prime power inputs modulo p and reassembles the result without carries. -/
private def carrylessPairSum (E E' : DigitSampleSpace → ZMod (p ^ (n + 1))) : DigitSampleSpace → ZMod (p ^ (n + 1)) :=
  carrylessProjectiveLine E E' (1 : ZMod p)

private theorem carryless_pair_sum_comm (E E' : DigitSampleSpace → ZMod (p ^ (n + 1))) : carrylessPairSum E E' = carrylessPairSum E' E := by
  funext ω
  simp [carrylessPairSum, carrylessProjectiveLine, carrylessFrameCombination, linearCombinationAtDigit, windowLogLinearForm, projectiveFrameMatrix, val_one, add_comm]
include hE
private theorem carryless_sum_uniform_with_each : IsLocallyUniform (commonRefinement (carrylessPairSum E E') E') ∧ IsLocallyUniform (commonRefinement (carrylessPairSum E E') E) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := locally_uniform_pair_iff.1 hE
  refine ⟨carryless_projective_pair_uniform ((1 : ZMod p) : OnePoint (ZMod p)) hE, ?_⟩
  rw [carryless_pair_sum_comm]
  exact carryless_projective_pair_uniform ((1 : ZMod p) : OnePoint (ZMod p)) (locally_uniform_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩)
/-- A distance to a shifted first input filtration bounds the sum of the squared norm gap and two squared contribution norms from below. -/
private theorem scaled_carryless_model_dist_sq_lower (c ϱ t : ℝ≥0) {x : W.M.F} (hx : IsFixedOverVariable E x) :
    (radialNorm (c • windowDigitFiltration D η l _ E) - radialNorm x) ^ 2 + radialNorm (c • complementWindowFiltration D η l _ (carrylessPairSum E E')) ^ 2 +
      radialNorm (ϱ • windowDigitFiltration D η l _ E') ^ 2 ≤
      dist ((c • complementWindowFiltration D η l _ (carrylessPairSum E E') ⊞₂ (c • windowDigitFiltration D η l _ E ⊞₂ ϱ • windowDigitFiltration D η l _ E'))
        ⊞₂ t • frameTruncationSum W _ ![E, E'])
        (x ⊞₂ t • frameTruncationSum W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := locally_uniform_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := locally_uniform_pair_iff.1 (carryless_sum_uniform_with_each hE).1
  have h₃₁ := (locally_uniform_pair_iff.1 (carryless_sum_uniform_with_each hE).2).2.2
  have hWindowFiltrationRegular : IsEquivariantReplicationFamily (windowDigitFiltration D η l (n + 1)) := weighted_digit_filtration_regular admissible_window_at_each_digit
  have hComplementWindowRegular : IsEquivariantReplicationFamily (complementWindowFiltration D η l (n + 1)) := weighted_digit_filtration_regular admissible_complement_at_each_digit
  obtain ⟨𝒦, hCone⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 hE)
  obtain ⟨T, -, ind⟩ := exists_uniform_indep_of_local Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up ind.symm
  have ker : ∀ ω ω', commonRefinement E E' ω = commonRefinement E E' ω' ↔
      commonRefinement (carrylessPairSum E E') E' ω = commonRefinement (carrylessPairSum E E') E' ω' := fun ω ω' ↦ by
    have := (projective_frame_same_truncation_fibers E E' (1 : ZMod p)).integerMatrixKernelPart ω ω'
    aesop
  have on : ∀ z ∈ 𝒦, IsNonpositiveOnFixedPoints z ∧ B.IsFinitelySupportedSubspace z := fun z hz ↦ ⟨hCone.replication_bound z hz,
    ((hCone.fix z hz).mono (Z' := commonRefinement E E') fun ω ω' e ↦
      funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have hFirstWindowMem : windowDigitFiltration D η l _ E ∈ 𝒦 := hCone.weightedDigitFiltration admissible_window_at_each_digit 0
  have hSecondWindowMem : windowDigitFiltration D η l _ E' ∈ 𝒦 := hCone.weightedDigitFiltration admissible_window_at_each_digit 1
  have hLimitPreservesCompatibility : complementWindowFiltration D η l _ E ∈ 𝒦 := hCone.weightedDigitFiltration admissible_complement_at_each_digit 0
  have hSecondComplementMem : complementWindowFiltration D η l _ E' ∈ 𝒦 := hCone.weightedDigitFiltration admissible_complement_at_each_digit 1
  have mF := (complement_box_window_eq_full_and_orth D η l h₁).1 ▸ hCone.flat.box _ hLimitPreservesCompatibility _ hFirstWindowMem
  have hBoxCompatibility := hCone.flat.box _ mF _ hSecondComplementMem
  have sum : windowDigitFiltration D η l _ E' ⊞₂ (kernelPartitionFiltration W E ⊞₂ complementWindowFiltration D η l _ E') = B.top W := by
    rw [cone_box_comm, hCone.flat.box_assoc_on_compatible_points mF hSecondComplementMem hSecondWindowMem, (complement_box_window_eq_full_and_orth D η l h₂).1, hB.top, (partition_joint_eq_box_of_indep h₁₂).1]
  obtain ⟨opposite_pairs, -, -, pairwise_split⟩ := complementPair (on _ hSecondWindowMem) (on _ hBoxCompatibility) sum
  simp [opposite_pairs.is_split_along_iff_pairing_sum_zero] at pairwise_split
  have hOppositeCompatibleWithFirst := fun x (hx : IsFixedOverVariable E x) ↦ (pairwise_split x ((hx.mono fun _ _ ↦ congrArg Prod.fst).on hB.ge)).2 (by
    have := pairing_sum_le_pairing_box x (kernelPartitionFiltration W E) (complementWindowFiltration D η l _ E')
    rw [cone_pairing_comm x (complementWindowFiltration ..), pairing_eq_zero_of_indep h₁₂.symm (hComplementWindowRegular.replication_bound _ h₂) (hComplementWindowRegular.eqv.idempotent_fixes_image h₂) hx] at this
    rw [hB.top, (pairing_joint_full_of_indep h₁₂ hx).1, cone_pairing_comm x (windowDigitFiltration ..),
      pairing_eq_zero_of_indep h₁₂.symm (hWindowFiltrationRegular.replication_bound _ h₂) (hWindowFiltrationRegular.eqv.idempotent_fixes_image h₂) hx]
    linarith)
  have opposite_pairs := smul_box_eq_zero_of_box_eq_zero opposite_pairs ϱ
  have hScaledComplementCompatible := (FlatLocus.smul ((pairwise_split _ (((hComplementWindowRegular.eqv.idempotent_fixes_image h₃).mono fun ω ω' e ↦ congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 (by
    obtain ⟨otherCone, h'⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 (carryless_sum_uniform_with_each hE).1)
    have mul_eq_zero_of_ne : ∀ {Z : DigitSampleSpace → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (carrylessPairSum E E') Z → IsFixedOverVariable Z y →
        conePairing (complementWindowFiltration D η l _ (carrylessPairSum E E')) y = 0 := fun h ↦ pairing_eq_zero_of_indep h (hComplementWindowRegular.replication_bound _ h₃) (hComplementWindowRegular.eqv.idempotent_fixes_image h₃)
    have proj_plane_conv_norm_sq_le : complementWindowFiltration D η l _ (carrylessPairSum E E') ⊞₂ complementWindowFiltration D η l _ E' = complementWindowFiltration D η l _ E ⊞₂ complementWindowFiltration D η l _ E' :=
      weighted_digits_box_projective_basis _ hE admissible_complement_at_each_digit
    have cS : complementWindowFiltration D η l _ (carrylessPairSum E E') ∈ otherCone := h'.weightedDigitFiltration admissible_complement_at_each_digit 0
    have hCarrylessWindowMem : windowDigitFiltration D η l _ (carrylessPairSum E E') ∈ otherCone := h'.weightedDigitFiltration admissible_window_at_each_digit 0
    have e₁ : conePairing (complementWindowFiltration D η l _ (carrylessPairSum E E')) (B.top W) = radialNorm (complementWindowFiltration D η l _ (carrylessPairSum E E')) ^ 2 := by
      rw [(hB.top.trans (partitionFiltration_eq_of_mutual_factor (fun ω ω' ↦ (ker ω ω').2) fun ω ω' ↦ (ker ω ω').1)), (pairing_joint_full_of_indep h₃₂ (hComplementWindowRegular.eqv.idempotent_fixes_image h₃)).1, ← (complement_box_window_eq_full_and_orth D η l h₃).1,
        h'.flat.add _ cS _ hCarrylessWindowMem _ cS, cone_pairing_self, (complement_box_window_eq_full_and_orth D η l h₃).2, add_zero]
    have e₂ := pairing_sum_le_pairing_box (complementWindowFiltration D η l _ (carrylessPairSum E E')) (windowDigitFiltration D η l _ E)
      (complementWindowFiltration D η l _ (carrylessPairSum E E') ⊞₂ complementWindowFiltration D η l _ E')
    have e₃ := pairing_sum_le_pairing_box (complementWindowFiltration D η l _ (carrylessPairSum E E')) (complementWindowFiltration D η l _ (carrylessPairSum E E')) (complementWindowFiltration D η l _ E')
    rw [cone_pairing_self, mul_eq_zero_of_ne h₃₂ (hComplementWindowRegular.eqv.idempotent_fixes_image h₂)] at e₃
    rw [mul_eq_zero_of_ne h₃₁ (hWindowFiltrationRegular.eqv.idempotent_fixes_image h₁)] at e₂
    rw [e₁, mul_eq_zero_of_ne h₃₂ (hWindowFiltrationRegular.eqv.idempotent_fixes_image h₂), ← (complement_box_window_eq_full_and_orth D η l h₁).1,
      cone_box_comm (complementWindowFiltration D η l _ E), hCone.flat.box_assoc_on_compatible_points hFirstWindowMem hLimitPreservesCompatibility hSecondComplementMem, ← proj_plane_conv_norm_sq_le]
    linarith)) c).flat_locus_smul_directions ϱ
  have hPosDensY := (FlatLocus.smul (hOppositeCompatibleWithFirst _ (hWindowFiltrationRegular.eqv.idempotent_fixes_image h₁)) c).flat_locus_smul_directions ϱ
  have hScaledFrameShiftCompatible := (FlatLocus.smul ((pairwise_split _ (on _ hCone.frame_truncation_sum).2).2 (by rw [← sum, hCone.flat.add _ hSecondWindowMem _ hBoxCompatibility _ hCone.frame_truncation_sum])) t).flat_locus_smul_directions ϱ
  have projectiveNumerator := FlatLocus.flat_locus_smul_directions (hOppositeCompatibleWithFirst x hx) ϱ
  have filtration_scale_zero_family := hScaledComplementCompatible.box opposite_pairs hPosDensY
  have mul_eq_zero_of_ne : ∀ {Z : DigitSampleSpace → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → IsFixedOverVariable Z y →
      conePairing (ϱ • windowDigitFiltration D η l _ E') y = 0 := fun h hy ↦ by
    rw [cone_pairing_smul_left, pairing_eq_zero_of_indep h.symm (hWindowFiltrationRegular.replication_bound _ h₂) (hWindowFiltrationRegular.eqv.idempotent_fixes_image h₂) hy, mul_zero]
  have residueIndexFintype := (fixed_over_variable_is_closed_cone _).1.smul c _ (hComplementWindowRegular.eqv.idempotent_fixes_image h₃)
  have hScaledComparison2 := (fixed_over_variable_is_closed_cone _).1.smul c _ (hWindowFiltrationRegular.eqv.idempotent_fixes_image h₁)
  rw [← FlatLocus.box_assoc_on_compatible_points opposite_pairs hScaledComplementCompatible hPosDensY, cone_box_comm _ (t • _), ← FlatLocus.box_assoc_on_compatible_points opposite_pairs hScaledFrameShiftCompatible filtration_scale_zero_family,
    cone_box_comm (t • _), dist_sq_box_opposite_shift opposite_pairs (filtration_scale_zero_family.box opposite_pairs hScaledFrameShiftCompatible) (projectiveNumerator.box opposite_pairs hScaledFrameShiftCompatible),
    filtration_scale_zero_family.pairing_box_eq_add_of_flat_locus opposite_pairs hScaledFrameShiftCompatible, projectiveNumerator.pairing_box_eq_add_of_flat_locus opposite_pairs hScaledFrameShiftCompatible, hScaledComplementCompatible.pairing_box_eq_add_of_flat_locus opposite_pairs hPosDensY, mul_eq_zero_of_ne h₃₂ residueIndexFintype, mul_eq_zero_of_ne h₁₂ hScaledComparison2,
    mul_eq_zero_of_ne h₁₂ hx, add_zero, sub_self, mul_zero, add_zero, add_le_add_iff_right]
  obtain ⟨otherCone, h'⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 (carryless_sum_uniform_with_each hE).2)
  have hScaledComplementMem : c • complementWindowFiltration D η l _ (carrylessPairSum E E') ∈ otherCone := h'.flat.smul c _ (h'.weightedDigitFiltration admissible_complement_at_each_digit 0)
  have distinguishedProfileMass : c • windowDigitFiltration D η l _ E ∈ otherCone := h'.flat.smul c _ (h'.weightedDigitFiltration admissible_window_at_each_digit 1)
  have mQ : t • truncationSumFiltration W _ (carrylessPairSum E E') ∈ otherCone := h'.flat.smul t _ (h'.truncation_sum_mem_frame_flat 0)
  have interp_generator_monotone : t • truncationSumFiltration W _ E ∈ otherCone := h'.flat.smul t _ (h'.truncation_sum_mem_frame_flat 1)
  have hecke_comparison_condition := (fixed_over_variable_is_closed_cone _).1.smul t _ (truncation_sum_nonnegative_fixed (W := W) h₃).2
  have hecke_transfer_condition := (fixed_over_variable_is_closed_cone _).1.smul t _ (truncation_sum_nonnegative_fixed (W := W) h₁).2
  have split : t • frameTruncationSum W _ ![E, E'] = t • truncationSumFiltration W _ (carrylessPairSum E E') ⊞₂ t • truncationSumFiltration W _ E := by
    rw [show frameTruncationSum W _ ![E, E'] = frameTruncationSum W _ ![carrylessPairSum E E', E] by
      rw [carryless_pair_sum_comm]
      refine Eq.trans ?_ (SameTruncationFibers.frame_truncation_sum (W := W)
        (projective_frame_same_truncation_fibers E' E (1 : ZMod p))
        (uniform_pair_of_uniform_frame.2 (locally_uniform_pair_iff.2 ⟨h₂, h₁, h₁₂.symm⟩))).symm
      unfold frameTruncationSum
      rw [fin_two_filtration_convolution, fin_two_filtration_convolution]
      exact cone_box_comm _ _, frameTruncationSum, fin_two_filtration_convolution, smul_box_distrib]
    rfl
  have hFirstConvolutionMem := h'.flat.box _ hScaledComplementMem _ mQ
  rw [split, h'.flat.box_translate_swap_middle hScaledComplementMem distinguishedProfileMass mQ interp_generator_monotone, cone_box_comm x,
    ← (box_dist_assoc_of_indep h₃₁ (h'.replication_bound _ mQ) hecke_comparison_condition hecke_transfer_condition hx).2,
    (box_product_identities_of_indep h₃₁ (h'.replication_bound _ hFirstConvolutionMem) (h'.replication_bound _ mQ) (h'.replication_bound _ (h'.flat.box _ hFirstConvolutionMem _ mQ))
      ((fixed_over_variable_is_closed_cone _).1.box _ residueIndexFintype _ hecke_comparison_condition) hecke_comparison_condition ((fixed_over_variable_is_closed_cone _).1.box _ hScaledComparison2 _ hecke_transfer_condition)
      ((fixed_over_variable_is_closed_cone _).1.box _ hecke_transfer_condition _ hx)).1,
    cone_box_comm (c • complementWindowFiltration ..), dist_comm, dist_left_box_eq_radial_norm, add_comm, add_le_add_iff_left, cone_box_comm,
    ← dist_left_box_eq_radial_norm (t • truncationSumFiltration W _ E) x, ← dist_left_box_eq_radial_norm (t • truncationSumFiltration W _ E) (c • windowDigitFiltration ..),
    dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h : FlatLocus p η l) {G : PrimePowerFiltration W (n + 1)} (hG : IsDiscriminantCoprimePrime D η l (n + 1) G) {c ϱ : ℝ≥0} (hShiftNonneg : c ≤ ϱ)
include h hG hShiftNonneg
/-- The scaled sum convolved with the second filtration is relatively equivalent to its carryless complementary window and individual window models. -/
private theorem scaled_sum_box_equiv_carryless_model : IsReductionCompatible (frameTruncationSum W _ ![E, E']) (c • kernelPartitionFiltration W (fun ω ↦ E ω + E' ω) ⊞₂ ϱ • G E')
    (c • complementWindowFiltration D η l _ (carrylessPairSum E E') ⊞₂ (c • windowDigitFiltration D η l _ E ⊞₂ ϱ • windowDigitFiltration D η l _ E')) := by
  have hPointwiseCompatibility := (locally_uniform_pair_iff.1 hE).2.1
  have hFirstIdentity := (locally_uniform_pair_iff.1 (carryless_sum_uniform_with_each hE).1).1
  set s1 : OnePoint (ZMod p) := ((1 : ZMod p) : OnePoint (ZMod p)) with hs1
  have hL := (locally_uniform_pair_iff.1 (projective_pair_uniform_and_equivalent hE s1).1).1
  have w := @admissible_window_at_each_digit p _ η l
  have one : ∀ i, IsDigitWeight p ((fun _ ↦ 1 : ℕ → ℝ → ℝ≥0) i) := fun _ ↦ IsDigitWeight.const 1
  have hc := projective_pair_equiv_carryless (D := D) (s := s1) (γ := c • (fun _ ↦ 1 : ℕ → ℝ → ℝ≥0))
    (γ' := ϱ • (fun _ ↦ windowIndicator η l : ℕ → ℝ → ℝ≥0)) (x := c • kernelPartitionFiltration W (projectiveLinearDigit E E' s1))
    (y := ϱ • G E') hE (le_trans (by norm_num) h.seven_le_prime) (fun i ↦ (one i).smul c)
    (fun i ↦ (w i).smul ϱ) ((fixed_over_variable_is_closed_cone _).1.smul c _ (partitionFiltration_fixed_by_stabilizer hL.1))
    ((fixed_over_variable_is_closed_cone E').1.smul ϱ _ (hG.is_equivariant_replication_family.eqv.idempotent_fixes_image hPointwiseCompatibility))
    (by rw [(weighted_digits_add_smul_pairing one one c hL).2.1, weighted_digits_one_eq_full hL]
        exact IsReductionCompatible.reductionChain_refl _ _)
    (by
      change IsReductionCompatible (truncationSumFiltration W _ E') _ (weightedDigitFiltration D _ _ E')
      rw [(weighted_digits_add_smul_pairing w w ϱ hPointwiseCompatibility).2.1]
      exact (hG.tendsto_of_approximation E' hPointwiseCompatibility).smul ϱ)
  change IsReductionCompatible _ _ (weightedDigitFiltration D _ _ (carrylessPairSum E E') ⊞₂ weightedDigitFiltration D _ _ E') at hc
  rw [(weighted_digits_add_smul_pairing one one c hFirstIdentity).2.1, weighted_digits_one_eq_full hFirstIdentity,
    (weighted_digits_add_smul_pairing w w ϱ hPointwiseCompatibility).2.1,
    ← (complement_box_window_eq_full_and_orth D η l hFirstIdentity).1, show projectiveLinearDigit E E' s1 = fun ω ↦ E ω + E' ω from funext fun ω ↦ by simp [hs1, projectiveLinearDigit, val_one]] at hc
  refine hc.trans (ray_equiv_of_common_shift_eq (t := 0) ?_)
  congr 1
  change _ ⊞₂ ϱ • windowDigitFiltration D η l _ E' = _
  set Y := windowDigitFiltration D η l (n + 1)
  obtain ⟨K₁, hK₁⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 (carryless_sum_uniform_with_each hE).1)
  obtain ⟨K₂, hK₂⟩ := exists_digit_frame_flat D (uniform_pair_of_uniform_frame.2 hE)
  have c₁ : complementWindowFiltration D η l _ (carrylessPairSum E E') ∈ K₁ := (hK₁.weighted_digit_pair_mem_flat admissible_complement_at_each_digit).1
  have y₁ : Y (carrylessPairSum E E') ∈ K₁ ∧ Y E' ∈ K₁ := hK₁.weighted_digit_pair_mem_flat w
  have y₂ : Y E ∈ K₂ ∧ Y E' ∈ K₂ := hK₂.weighted_digit_pair_mem_flat w
  have proj_plane_conv_norm_sq_le : Y (carrylessPairSum E E') ⊞₂ Y E' = Y E ⊞₂ Y E' := weighted_digits_box_projective_basis s1 hE w
  have k₁ := hK₁.flat
  have k₂ := hK₂.flat
  rw [show ϱ • Y E' = c • Y E' ⊞₂ (ϱ - c) • Y E' by rw [smul_box_smul_same, add_tsub_cancel_of_le hShiftNonneg], smul_box_distrib, k₁.box_assoc_on_compatible_points (k₁.smul c _ c₁) (k₁.smul c _ y₁.1)
      (k₁.box _ (k₁.smul c _ y₁.2) _ (k₁.smul _ _ y₁.2)),
    ← k₁.box_assoc_on_compatible_points (k₁.smul c _ y₁.1) (k₁.smul c _ y₁.2) (k₁.smul _ _ y₁.2), ← smul_box_distrib c, proj_plane_conv_norm_sq_le,
    smul_box_distrib c, k₂.box_assoc_on_compatible_points (k₂.smul c _ y₂.1) (k₂.smul c _ y₂.2) (k₂.smul _ _ y₂.2)]
/-- The pairing of the scaled sum model with a first input fixed filtration is bounded by the product of the scaled window norm and its norm. -/
theorem IsDiscriminantCoprimePrime.pairing_scaled_sum_le_window_norm {x : W.M.F} (hx : IsFixedOverVariable E x) :
    conePairing (c • kernelPartitionFiltration W (fun ω ↦ E ω + E' ω) ⊞₂ ϱ • G E') x ≤ radialNorm (c • G E) * radialNorm x := by
  have hN := scaled_sum_box_equiv_carryless_model hE h hG hShiftNonneg
  generalize c • kernelPartitionFiltration W (fun ω ↦ E ω + E' ω) ⊞₂ ϱ • G E' = u at hN ⊢
  rw [radial_norm_smul c, (hG.tendsto_of_approximation E (locally_uniform_pair_iff.1 hE).1).slopeMeasure.2.1, ← radial_norm_smul c]
  set a := radialNorm (c • windowDigitFiltration D η l _ E)
  by_contra! hlt
  have hδ := sub_pos.2 hlt
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) * (conePairing u x - a * radialNorm x) = radialNorm u ^ 2 + 1 :=
    ⟨⟨_, div_nonneg (by positivity) hδ.le⟩, div_mul_cancel₀ _ hδ.ne'⟩
  have k := (Real.sqrt_le_iff.1 ((le_ciInf fun t ↦ Real.sqrt_le_iff.2 ⟨dist_nonneg, (scaled_carryless_model_dist_sq_lower hE c ϱ t ((fixed_over_variable_is_closed_cone E).1.smul s x hx)).trans'
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))⟩).trans ((hN.ray_dist_eq_transport_dist (s • x)).symm.le.trans (ray_dist_le_dist _ _ _)))).2
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul s x, cone_pairing_smul_right s u x] at k
  nlinarith [sq_nonneg a]
end

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The frame truncation sum is invariant under invertible matrix transforms and equals the convolution of full frame truncations over all depths. -/
theorem frame_sum_unit_matrix_invariant {n : ℕ} {E : σ → DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : frameTruncationSum W n (fun α => windowLogLinearForm (g α) E) = frameTruncationSum W n E ∧
      frameTruncationSum W n E = finsetBoxFold (Finset.range n) fun i => kernelPartitionFiltration W fun ω α => reducedSubspaceHom p i (E α ω) :=
  ⟨SameTruncationFibers.frame_truncation_sum (same_truncation_fibers_of_unit_matrix E hg) hE, frame_truncation_sum_eq_depth_sum hE⟩

/-- The frame truncation sum has a block supported opposite compatible with every outside filtration and with every filtration fixed by a single digit layer. -/
theorem frame_truncation_has_opposite {n : ℕ} {E : σ → DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform fun ω α => E α ω) {B : DigitBlock}
    (hB : B.Is fun ω α => E α ω) : ∃ oppositeFiltration, ValuedFiltration.IsOppositeFiltration (frameTruncationSum W n E) oppositeFiltration ∧
        (IsNonpositiveOnFixedPoints (frameTruncationSum W n E) ∧ B.IsFinitelySupportedSubspace (frameTruncationSum W n E)) ∧
      (IsNonpositiveOnFixedPoints oppositeFiltration ∧ B.IsFinitelySupportedSubspace oppositeFiltration) ∧ (∀ y, B.IsOffDivisor W y → ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W n E) oppositeFiltration y) ∧
      ∀ i < n, ∀ y, IsFixedOverVariable (fun ω α => zmodBaseDigit p i (E α ω)) y → ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W n E) oppositeFiltration y :=
  exists_frame_truncation_opposite hE hB

theorem substitutionPullback {n : ℕ} {E : σ → DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsLocallyUniform fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, IsDigitWeight p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, IsFixedOverVariable (windowLogLinearForm (g α) E) (x α))
    (h : ∀ α, IsReductionCompatible (truncationSumFiltration W (n + 1) (windowLogLinearForm (g α) E)) (x α) (weightedDigitFiltration D (n + 1) (γ α) (windowLogLinearForm (g α) E)))
        (hp : 3 ≤ p) :
    IsReductionCompatible (frameTruncationSum W (n + 1) E) (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ fun α =>
      finsetBoxFold (Finset.range (n + 1)) fun i => D.specialFiberSingleDigitFiltration (γ α i) (linearCombinationAtDigit i (g α) E)) := by
  convert (frame_equiv_of_rowwise_digit_models (D := D) hE hg hγ hx h hp) using 2
  funext α
  exact finset_box_fold_congr_on fun i hi ↦ by rw [digit_carryless_frame_combination _ _ (mem_range.1 hi)]

theorem frame_relative_equiv_iff_subframe {n : ℕ} {E : σ → DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : IsFixedOverVariable (fun ω β => E (i β) ω) x) (hy : IsFixedOverVariable (fun ω β => E (i β) ω) y) :
    IsReductionCompatible (frameTruncationSum W n E) x y ↔ IsReductionCompatible (frameTruncationSum W n (E ∘ i)) x y := by
  classical
  have hu := (locally_uniform_pi_iff.1 hE).1
  obtain ⟨𝒦, hCone, hm, hN⟩ := exists_flat_cone_of_indep_family (W := W) (locally_uniform_pi_iff.1 hE).2 fun α ↦ truncation_sum_nonnegative_fixed (hu α)
  set s := univ.filter fun α ↦ α ∉ Set.range i
  set V := finsetBoxFold s fun α ↦ truncationSumFiltration W n (E α)
  have hsplit : frameTruncationSum W n E = V ⊞₂ frameTruncationSum W n (E ∘ i) := by
    have hu : univ = s ∪ univ.map i := by
      grind
    rw [frameTruncationSum, frameTruncationSum, hu, hCone.flat_convolution_disjoint_union (disjoint_left.2 fun α (h1 : α ∈ s) h2 ↦
      (mem_filter.1 h1).2 (by simp_all))
      fun α _ ↦ hm α, hCone.finset_box_map_embedding i fun β _ ↦ hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) ↦ E α ω
  show commonRayDistance _ x y = 0 ↔ commonRayDistance _ x y = 0
  rw [hsplit, relative_dist_box_indep (Y := Y) (indep_of_disjoint_uniform_coordinates hE (fun α ↦ α ∉ Set.range i)
      (fun ω ω' e ↦ funext fun a ↦ e a a.2) fun ω ω' e ↦ funext fun β ↦ e (i β) (by simp))
      (hN _ (hCone.finset_box_fold_mem_cone fun α _ ↦ hm α)) ?_ ?_ hx hy]
  · exact (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun α hα ↦
      IsFixedOverVariable.mono (truncation_sum_nonnegative_fixed (hu α)).2 fun _ _ e ↦ congrFun e ⟨α, (mem_filter.1 hα).2⟩
  · exact (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun β _ ↦ IsFixedOverVariable.mono (truncation_sum_nonnegative_fixed (hu (i β))).2 fun _ _ e ↦ congrFun e β

open DigitCombination NNReal Fin DigitFrameOperations in
/-- The weighted plane norm obeys the explicit bound, with rigidity and shifted nonnegativity at equality for at least three points outside the evaluation point. -/
theorem plane_norm_bound_and_equality_case (h : FlatLocus p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsDigitWeight p γ)
    {q y : PrimePowerFiltration W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (hPlaneLiftWitness : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (j + 1) L) (q L) (degreeDefect D η l j ϱ γ L))
    (ny : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (j + 1) L) (y L) (degreeDefect D η l j ϱ 0 L))
        {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    radialNorm (realPlaceFourierKernel p C (indexedStep q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * windowLogWidth η) + ∫ μ, (exists_fiber_norm_density C).choose μ (γ μ) ∂logDigitMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * windowLogWidth η) + ∫ μ, (exists_fiber_norm_density C).choose μ (γ μ) ∂logDigitMeasure p ≤
        radialNorm (realPlaceFourierKernel p C (indexedStep q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      IsReductionCompatible (frameTruncationSum W (j + 1) ![E₁, E₂]) (realPlaceFourierKernel p C (indexedStep q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • pairWindowBaseFiltration D η l j E₁ E₂ ⊞₂ endpointDigitPlaneConvolution D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (indexedStep q y E₁ E₂) s ⊞₂ t • frameTruncationSum W (j + 1) ![E₁, E₂])) := by
  have := h.seven_le_prime
  have hw := @isDigitWeight_windowIndicator p _ η l
  have hz : IsDigitWeight p 0 := .const 0
  have h1 := hγ.mul $ complement_indicator_admissible η l
  have h2 := hγ.mul hw
  have hf := uniform_pair_of_uniform_frame.2 hE

  -- Coincident endpoints have disjoint weights. Distinct endpoint digits are independent.
  let X := fun v : OnePoint (ZMod p) ↦ D.specialFiberSingleDigitFiltration (γ * (1 - windowIndicator η l)) (projectiveLinearDigit (zmodBaseDigit p 0 ∘ E₁) (zmodBaseDigit p 0 ∘ E₂) v) ⊞₂
    D.specialFiberSingleDigitFiltration (γ * windowIndicator η l) (projectiveLinearDigit (zmodBaseDigit p j ∘ E₁) (zmodBaseDigit p j ∘ E₂) v)
  let Z := endpointDigitPlaneConvolution D η l j γ C E₁ E₂ s
  obtain ⟨ep, es, en⟩ : realPlaceFourierKernel p C X s = Z ∧
      radialNorm Z ^ 2 = ∫ μ, (exists_fiber_norm_density C).choose μ (γ μ) ∂logDigitMeasure p ∧
      IsNonpositiveOnFixedPoints Z := by
    rw [← D.digit_measure_eq_logDigitMeasure $ by omega]
    have u := joint_uniform_digit_pair hE j.succ_pos
    have w := joint_uniform_digit_pair hE j.lt_succ_self
    unfold Z endpointDigitPlaneConvolution
    obtain rfl | hj := eq_or_ne j 0
    rw [← plane_convolution_add_disjoint_weights D u h1 C s h2 fun μ ↦ by
      cases window_indicator_eq_zero_or_one η l μ
      all_goals simp [*]]
    have a := h1.add h2
    rw [plane_digit_norm_sq_integral D u a C s]
    refine ⟨?_, ?_, plane_digit_convolution_nonnegative D u a C s⟩
    congr 1
    funext v
    exact (D.add h1 h2 (locally_uniform_pair_iff.1 (projective_pair_uniform_and_equivalent u v).1).1).symm
    swap
    have hi :=
      indep_of_disjoint_uniform_coordinates (uniform_full_digit_tuple hf) (·.2.val = 0)
        (fun _ _ e ↦ congrArg₂ Prod.mk (e (0, 0) rfl) $ e (1, 0) rfl)
        fun _ _ e ↦ congrArg₂ Prod.mk (e (0, last j) hj) $ e (1, last j) hj
    have n := plane_digit_convolution_nonnegative D u h1 C s
    have f := plane_digit_convolution_fixed D u h1 C s
    have g := plane_digit_convolution_fixed D w h2 C s
    refine ⟨D.fiber_line_box_eq_box_fibers u hi h1 C _ (fun v _ ↦ projective_digit_filtration_fixed D w h2 v) s, ?_,
      (invariant_part_box_of_indep hi n f g).2 $ plane_digit_convolution_nonnegative D w h2 C s⟩
    obtain ⟨zero, i, -⟩ := (exists_fiber_norm_density C).choose_spec
    rw [radial_norm_sq_box, pairing_eq_zero_of_indep hi n f g, mul_zero, add_zero,
      plane_digit_norm_sq_integral D u h1 C s, plane_digit_norm_sq_integral D w h2 C s, ← integral_add
        (i _ h1 _ D.isFiniteMeasure_digit_system D.measure_compl_digit_interval) $
        i _ h2 _ D.isFiniteMeasure_digit_system D.measure_compl_digit_interval]
    all_goals
      congr 1
      funext μ
      cases window_indicator_eq_zero_or_one η l μ
      all_goals simp [*]

  -- Complete the window base to the top of the digit block.
  obtain ⟨B, hB⟩ := exists_block_of_uniform hf
  obtain ⟨N, hn, ⟨hN, hS⟩, -, hoff, hd⟩ := exists_frame_truncation_opposite (W := W) hf hB
  let Y := fun v ↦ weightedDigitFiltration D (j + 1) (successorDigitWeight η l j ϱ γ) (carrylessProjectiveLine E₁ E₂ v) ⊞₂ weightedDigitFiltration D (j + 1) (successorDigitWeight η l j ϱ 0) (projectiveComplementDigit E₁ E₂ v)
  have ha i := hw.isLeftConst_ite_le $ i < j
  have hc i := (@isDigitWeight_one p _).subtractProfiles (ha i).1
  obtain ⟨u, w, r⟩ := locally_uniform_pair_iff.1 hE
  obtain ⟨_, H⟩ := exists_digit_frame_flat D hf
  obtain ⟨x, y'⟩ := H.weighted_digit_pair_mem_flat ha
  obtain ⟨z, t⟩ := H.weighted_digit_pair_mem_flat hc
  have good x m := And.intro (H.replication_bound x m) $ (H.fix x m).on hB.ge
  have base := good _ $ H.flat.box _ x _ y'
  have sum := (H.flat.box_translate_swap_middle x y' z t).trans (c := B.top W) $ by
    rw [← (weighted_digits_add_smul_pairing ha hc 1 u).1, ← (weighted_digits_add_smul_pairing ha hc 1 w).1,
      ← Pi.sub_def, add_tsub_cancel_of_le ?_,
      weighted_digits_one_eq_full u, weighted_digits_one_eq_full w, hB.top]
    · symm
      rw [full_filtration_eq_coord_convolution hf univ $ by simp [funext_iff], fin_two_filtration_convolution]
      rfl
    intro i
    dsimp
    split
    · apply Set.indicator_le_self
    simp
  obtain ⟨ho, hno, hso, hk⟩ := complementPair base (good _ $ H.flat.box _ z _ t) sum
  generalize _ ⊞₂ B.negateInput W = R, eq : weightedDigitFiltration D .. ⊞₂ _ = A at *
  have fix := @(@weighted_digit_filtration_regular p _ W D _ j.succ _ ha).eqv.idempotent_fixes_image
  have sq := @successor_digit_pairing p _ W D η l _ h j 1 1 0 0 hz hz
  unfold degreeDefect successorDigitWeight at sq
  simp [cone_pairing_self] at sq

  -- Prove the decomposition and both splitting properties in each projective basis.
  have left i := h1.isLeftConst_ite_le $ i = 0
  have right i := h2.isLeftConst_ite_le $ i = j
  have hb i := (left i).add $ right i
  choose formula split zero hs using show ∀ v ∈ C, Y v = X v ⊞₂ ϱ • A ∧
      IsSplitAlongFiltration A R (X v) ∧ conePairing A (X v) = 0 ∧
      IsSplitAlongFiltration (frameTruncationSum W _ ![E₁, E₂]) N (Y v) by
    intro v _
    have pair := carryless_projective_pair_uniform v hE
    obtain ⟨f, g, d⟩ := locally_uniform_pair_iff.1 pair
    obtain ⟨_, G⟩ := exists_digit_frame_flat D $ uniform_pair_of_uniform_frame.2 pair
    obtain ⟨m, n⟩ := G.weighted_digit_pair_mem_flat ha
    have := G.weighted_digit_pair_mem_flat hc
    have k := G.flat
    have e := (weighted_digits_add_smul_pairing (D := D) left right 1 f).1
    simp [weighted_digits_single_weight, f, digit_carryless_projective_line] at e
    have r := (G.weighted_digit_pair_mem_flat hb).1
    subst A
    unfold X
    rw [← e, Pi.add_def]
    rw [← weighted_digits_box_projective_basis v hE ha] at hk sum ⊢
    refine ⟨?_, (hk _ $ (G.fix _ r).on fun _ _ he ↦
      ((projective_frame_same_truncation_fibers _ _ v).integerMatrixKernelPart _ _).1 $ hB.ge he).2 ?_, ?_, hn.is_split_along_iff_flat_locus.2 ?_⟩
    · unfold Y
      rw [smul_box_distrib, ← k.box_assoc_on_compatible_points r (k.smul _ _ m) $ k.smul _ _ n,
        ← (weighted_digits_add_smul_pairing ha ha ϱ f).2.1,
        ← (weighted_digits_add_smul_pairing ha ha ϱ g).2.1,
        Pi.smul_def, ← (weighted_digits_add_smul_pairing hb (fun i ↦ (ha i).smul ϱ) 1 f).1]
      congr 2
      all_goals simp [funext_iff, successorDigitWeight, add_left_comm, add_comm]
    · rw [← sum, ← weighted_digits_box_projective_basis v hE hc, k.add _ (k.box _ m _ n) _ (k.box _ this.1 _ this.2) _ r]
    · rw [cone_pairing_comm, k.add _ m _ n _ r, pairing_eq_zero_of_indep d (G.replication_bound _ r)
        ((weighted_digit_filtration_regular hb).eqv.idempotent_fixes_image f) $ fix g,
        (weighted_digits_add_smul_pairing hb ha 1 f).2.2, add_zero]
      refine sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae $ .of_forall fun μ ↦ ?_
      cases window_indicator_eq_zero_or_one η l μ
      all_goals simp [ite_apply, *]
      grind
    apply FlatLocus.box hn
    all_goals
      refine (is_cone_compatible_with_opposites hn).finsetBoxFold fun i hi ↦ ?_
      rw [mem_range] at hi
      refine hn.is_split_along_iff_flat_locus.1 $ hd i hi _ $
        ((D.eqv _ $ successor_digit_weight_admissible ‹_› i).idempotent_fixes_image $
          uniform_digit_of_lt_length ‹_› hi).mono ?_
      simp [carrylessProjectiveLine, ← carryless_second_row_eq_complement, digit_carryless_frame_combination _ _ hi]
      simp +contextual [IsDeterminedBy, linearCombinationAtDigit, windowLogLinearForm, funext_iff]

  -- Shift the convolution by the common base and compute its squared norm.
  subst A
  have cmp := plane_norm_le_and_equiv_of_eq hn C hs (fun v _ ↦
    let ⟨f, g, _⟩ := locally_uniform_pair_iff.1 (projective_pair_uniform_and_equivalent hE v).1
    projective_pair_equiv_carryless v hE (by omega) (successor_digit_weight_admissible hγ)
      (successor_digit_weight_admissible hz) (hq.idempotent_fixes_image f) (hy.idempotent_fixes_image g)
      (hPlaneLiftWitness _ f) $ ny _ g) s
  have plane := (fiber_congr_on_finset formula s).trans $ plane_convolution_shift ho split ϱ s
  have orth := (pairing_plane_convolution_of_compatible ho split s).trans $ sum_eq_zero zero
  rw [ep] at plane orth
  have norm := congrArg (radialNorm · ^ 2) plane
  rw [radial_norm_sq_box, radial_norm_smul, es, cone_pairing_smul_right, cone_pairing_comm, orth,
    mul_pow, radial_norm_sq_box, sq u, sq w, pairing_eq_zero_of_indep r (H.replication_bound _ x)
      (fix u) $ fix w] at norm
  simp [← two_mul] at norm
  rw [add_comm, mul_left_comm, ← mul_assoc] at norm
  simp [← norm, sq_le_sq₀, radial_norm_nonneg, pairWindowBaseFiltration, windowDigitFiltration,
    weighted_digits_up_eq_zero_extend j.le_succ fun _ ↦ hw, u, w]
  refine ⟨cmp.1, fun ge hc hs' ↦ have hr := cmp.2 ge hc hs'; ⟨by rwa [cone_box_comm, ← plane], hr.replication_bound hn (plane_convolution_compatible hn hs s) (plane ▸ (replication_bound_box_either_opposite ho ⟨base.1, base.2.finite_support_of_local_fixedness⟩
    ⟨hno, hso.finite_support_of_local_fixedness⟩ en (ep ▸ plane_convolution_compatible ho split s) _).1) fun x hx ↦
    let p := outside_block_of_negligible_filtration B hx
    ⟨hoff x p, pairing_block_away_eq_zero hN hS p⟩⟩⟩

/-- Capping a scaled admissible digit filtration at a smaller coefficient gives the filtration scaled by that coefficient. -/
theorem IsDiscriminantCoprimePrime.capped_scaled_filtration_eq_smul (h : FlatLocus p η l) {j : ℕ} {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
    {c ϱ : ℝ≥0} (hShiftNonneg : c ≤ ϱ)
    {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) : shiftedProjection W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, hI⟩ := exists_uniform_indep_of_local (ZMod (p ^ j)) hE.1
  have hP := locally_uniform_pair_iff.mpr ⟨hE, h₂, hI.symm⟩
  have hR := hG.is_equivariant_replication_family
  rw [shiftedProjection_eq_of_joint_uniform (y := fun E ↦ ϱ • G E) (fun g L hL ↦ by rw [smul_comm, hR.eqv g L hL]) c hP]
  have hK := fixed_over_variable_is_closed_cone (X := W.M.F) E
  cases j with
  | zero =>
    have hz : ∀ {L : DigitSampleSpace → ZMod (p ^ 0)}, IsLocallyUniform L → G L = 0 := fun hL ↦
      dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((hG.radial_norm_sq_eq_weighted_rank_sum h hL).trans (by simp)))
    rw [show (fun ω ↦ E ω + E' ω) = fun _ ↦ 0 from funext fun _ ↦ Subsingleton.elim (h := subsingleton_iff.mpr (pow_zero p)) _ _, partitionFiltration_const, hz hE, hz h₂, smul_cone_origin, smul_cone_origin, box_zero_right]
    exact proj_eq_self_of_mem_closed_convex (hK.1.is_nonempty_closed_geodesic_convex hK.2) hK.1.zero
  | succ n =>
  set A : DigitSampleSpace → ZMod (p ^ (n + 1)) := fun ω ↦ E ω + E' ω with hA
  have hS := Indep.shearTransform hE hI.symm Equiv.addRight
  have hAE : Indep E A := (Indep.shearTransform h₂ hI Equiv.addLeft).2.symm
  have hScaledSumFixed : IsFixedOverVariable A (c • kernelPartitionFiltration W A) := (fixed_over_variable_is_closed_cone A).1.smul c _ (partitionFiltration_fixed_by_stabilizer hS.1.1)
  have hu := hK.1.smul c _ (hR.eqv.idempotent_fixes_image hE)
  have hF' := fun t ↦ (fixed_over_variable_is_closed_cone E').1.smul t _ (hR.eqv.idempotent_fixes_image h₂)
  have hN' := (hR.replication_bound _ h₂).smul
  have hN := (hR.replication_bound _ hE).smul c
  set z := ϱ • G E' ⊞₂ c • kernelPartitionFiltration W A with hz
  show proj {y | IsFixedOverVariable E y} z = c • G E
  have hpr := proj_closed_cone_properties hK.1 hK.2 z
  set m := proj {y : W.M.F | IsFixedOverVariable E y} z
  have hnm : radialNorm m ^ 2 ≤ radialNorm (c • G E) * radialNorm m := by
    rw [← hpr.2.1, hz, cone_box_comm]
    exact hG.pairing_scaled_sum_le_window_norm hP h hShiftNonneg hpr.1
  have h1 : radialNorm m ≤ radialNorm (c • G E) := by nlinarith [radial_norm_nonneg (c • G E)]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [smul_box_smul_same, tsub_add_cancel_of_le hShiftNonneg]
  have hIndependentBoxRearrange := (box_product_identities_of_indep hS.2.symm (hN' (ϱ - c)) (hN' c) (by grind)
    (hF' _) (hF' _) (fixed_over_variable_is_closed_cone A).1.zero hScaledSumFixed).2.2
  rw [box_zero_right, cone_box_comm 0, box_zero_right] at hIndependentBoxRearrange
  have hshift := box_shift_eq_of_le_scaled_partition (fun g L hL ↦ by rw [smul_comm, hR.eqv g L hL]) ((hG.le_scaled_partition_of_weight_le h).smul c) hE
      hAE fun a ↦ -a
  rw [show (fun ω ↦ E ω + -A ω) = fun ω ↦ ((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω from funext fun ω ↦ by simp_all, hG.unit _ E' h₂] at hshift
  have hUniformPointwiseBound : radialNorm (c • G E) ^ 2 ≤ conePairing (c • G E) z := by
    rw [hz, hX, ← hIndependentBoxRearrange, hshift]
    linarith [pairing_sum_le_pairing_box (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • kernelPartitionFiltration W A), pairing_sum_le_pairing_box (c • G E) (c • G E) (c • kernelPartitionFiltration W A),
      cone_pairing_self (c • G E), pairing_eq_zero_of_indep hI.symm hN hu (hF' (ϱ - c)), pairing_eq_zero_of_indep hAE hN hu hScaledSumFixed]
  exact (dist_le_zero.1 (by nlinarith [hpr.2.2.2.2 _ hu, cone_pairing_comm z (c • G E)])).symm
end

section
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]
open RelativeFiltrationLimits

def IsNonnegSquareIntegrable (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂slopeGapLaw (x d) (V d) ≤ ε

/-- An equivariant relative ultralimit packages a normalized target, an embedding, and sequence limits controlled by relative distances. -/
structure EquivariantRelativeUltralimit (a : SubspaceSystemAction Γ M) (V : ℕ → M.F) where
  N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)
  mass : N.totalValuation = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  gradedTarget : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N
  low : (ℕ → M.F) → N.F
  low_dist_eq_relative_ultralimit : ∀ x y, IsNonnegSquareIntegrable V x → IsNonnegSquareIntegrable V y →
    dist (low x) (low y) = realUltralimit U fun d => commonRayDistance (V d) (x d) (y d)
  embedding_eq_low_of_shift : ∀ u, gradedTarget.actOnFiltration2 u = low fun d => u ⊞₂ V d
  b : SubspaceSystemAction Γ N
  action_on_low_eq_pointwise_action : ∀ g x, IsNonnegSquareIntegrable V x → b.actOnFiltration2 g (low x) = low fun d => a.actOnFiltration2 g (x d)
  action_commutes_with_subspace_embedding : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (gradedTarget.gradedTarget ι S) = gradedTarget.gradedTarget ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, conePairing (V d) (realPlaceFourierKernel p C z s) ≤ ∑ v ∈ C, conePairing (V d) (z v)) →
    gradedTarget.actOnFiltration2 (realPlaceFourierKernel p C z s) = realPlaceFourierKernel p C (fun v => gradedTarget.actOnFiltration2 (z v)) s

/-- An eventually invariant base sequence in a unit mass system admits an equivariant relative ultralimit. -/
theorem nonempty_equivariant_relative_ultralimit (hM : M.totalValuation = 1) (a : SubspaceSystemAction Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.actOnFiltration2 g (V d) = V d) : Nonempty (EquivariantRelativeUltralimit a V) := by
  let H : ℕ → Subgroup Γ := fun d ↦
    @MulAction.stabilizer Γ M.F _ (toF a).quotientAction (V d)
  choose N gradedTarget V' b transportByMap fix commutes_with_action bot using fun d ↦
    exists_equivariant_plane_conv_extension (a.comp (H d).subtype) (V d) fun g ↦ g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := ultralimit_order_map_compat 𝒰 N M.totalValuation fun d ↦ (gradedTarget d).totalValuation.le
  obtain ⟨B, π, hπ, hB⟩ :=
    exists_action_of_eventual_subgroups U H (fun g ↦ h𝒰 (h g)) fun d ↦ toF (b d)
  have family_is_ultrafilter_tight : ∀ x, IsNonnegSquareIntegrable V x → IsUltrafilterTight 𝒰 fun d ↦ (gradedTarget d).actOnFiltration2 (x d) ⊞₂ V' d := fun x hx ε hε ↦ by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd ↦ (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [dist_truncate_sq_eq_tail_integral, embedded_shift_slope_measure (transportByMap d)]
    exact (integral_mono (integrable_gaussian_tail_shifted (slope_difference_mem_lp_two _ _) _)
      (integrable_gaussian_tail_shifted (slope_difference_mem_lp_two _ _) A) fun t ↦
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by bound) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.tendsto_total_valuation_ultralimit
              (tendsto_const_nhds.congr fun d ↦ ((gradedTarget d).totalValuation.trans hM).symm)
            U := 𝒰, hU := h𝒰, gradedTarget := U.inducedRankedMorphism gradedTarget
            low := fun x ↦ U.filtrationUltralimit fun d ↦ (gradedTarget d).actOnFiltration2 (x d) ⊞₂ V' d
            low_dist_eq_relative_ultralimit := fun x y hx hy ↦ ((((U.subspaceLatticeUltraproduct Unit).ultralimit_map_compatibility (family_is_ultrafilter_tight x hx) (family_is_ultrafilter_tight y hy)).congr
              fun d ↦ relative_shift_dist_eq (transportByMap d) (x d) (y d)).limUnder_eq).symm
            embedding_eq_low_of_shift := fun u ↦ (U.induced_morphism_filtration_eq gradedTarget u).trans
              (congrArg U.filtrationUltralimit (funext fun d ↦ (normalized_embedding_box_shift (transportByMap d) u).symm))
            b := ⟨B.toSubspaceSystemAction, B.subspaceRank⟩
            action_on_low_eq_pointwise_action := fun g x hx ↦ ?_
            action_commutes_with_subspace_embedding := fun g ι _ S ↦ ?_
            bot := fun C z s hV ↦ by
              rw [U.induced_morphism_filtration_eq, LatticeUltralimit.filtrationUltralimit,
                (U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr (h𝒰 (hV.mono fun d hd ↦ bot d C z s hd))]
              simp [U.induced_morphism_filtration_eq]
              exact (projective_conv_ultralimit p _ _ U (fun d ↦ (gradedTarget d).totalValuation.le) _ fun v _ ↦
                LatticeUltralimit.ultrafilter_bounded_morphism_filtration gradedTarget _).symm }⟩
  · refine (U.action_ultraproduct_filtration (b := B) (φ := fun d ↦ (b d).hom (π g d)) (fun d ↦ (b d).subspaceRank _)
      (hB g Unit) (family_is_ultrafilter_tight x hx)).trans
        ((U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr ((hπ g).mono fun d hd ↦ ?_))
    generalize π g d = k at hd ⊢
    subst hd
    rw [map_filtration_convolution]
    exact congrArg₂ (· ⊞₂ ·) (ValuedFiltration.ext (funext fun c ↦ commutes_with_action d k Unit _)) (fix d k)
  · refine (hB g ι _).trans (U.cls_eq_of_eventually_eq ((hπ g).mono fun d hd ↦ ?_))
    generalize π g d = k at hd ⊢
    bound

theorem uniform_slope_tails_of_eventually_law {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, slopeGapLaw (x d) (V d) = slopeGapLaw y y') : IsNonnegSquareIntegrable V x := fun ε hε ↦ by
  obtain ⟨A, hA⟩ := ((tendsto_dist_truncate_ultralimit (slope_difference_mem_lp_two y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd ↦ hd ▸ hA⟩

theorem shift_has_uniform_slope_tails (V : ℕ → M.F) (u : M.F) : IsNonnegSquareIntegrable V fun d => u ⊞₂ V d :=
  uniform_slope_tails_of_eventually_law (Eventually.of_forall fun d ↦ slope_difference_box_right_eq_zero (V d) u)

theorem IsNonnegSquareIntegrable.congr {V x y : ℕ → M.F} (h : IsNonnegSquareIntegrable V x) (e : ∀ᶠ d in atTop, x d = y d) : IsNonnegSquareIntegrable V y :=
  fun ε hε ↦ (h ε hε).imp fun _ hA ↦ (hA.and e).mono fun _ ⟨hd, hxy⟩ ↦ hxy ▸ hd

namespace EquivariantRelativeUltralimit

variable {a : SubspaceSystemAction Γ M} {V : ℕ → M.F} (T : EquivariantRelativeUltralimit a V)

private theorem exists_eventually_bounded_base_dist {x : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.totalValuation, hA.mono fun d hd ↦ ?_⟩
  nlinarith [dist_sq_le_clipped_integral_add_mass (x d) (V d) A]

private theorem tendsto_relative_dist_to_low {x y : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) (hy : IsNonnegSquareIntegrable V y) :
    Tendsto (fun d ↦ commonRayDistance (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := exists_eventually_bounded_base_dist hx
  obtain ⟨C', hC'⟩ := exists_eventually_bounded_base_dist hy
  rw [T.low_dist_eq_relative_ultralimit x y hx hy]
  refine tendsto_real_ultralimit_of_bounded T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd ↦ ?_))
  rw [abs_of_nonneg (ray_dist_nonneg _ _ _)]
  exact (ray_dist_triangle _ _ _ _).trans (add_le_add ((ray_dist_le_dist _ _ _).trans hd.1)
    ((ray_dist_le_dist _ _ _).trans (by rw [dist_comm]
                                        simp_all)))

theorem low_base_eq_zero : T.low V = 0 := by
  simpa only [box_zero_left, RankPreservingSubspaceMorphism.filtration_action_zero2] using (T.embedding_eq_low_of_shift 0).symm

private theorem tendsto_base_dist_to_low_norm {x : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) :
    Tendsto (fun d ↦ dist (x d) (V d)) T.U (𝓝 (radialNorm (T.low x))) := by
  have e := tendsto_relative_dist_to_low T hx
    ((shift_has_uniform_slope_tails V 0).congr (.of_forall fun d ↦ box_zero_left (V d)))
  rw [T.low_base_eq_zero] at e
  simpa only [relative_dist_eq_of_pairing_add (pairing_left_box _ _), radialNorm] using e

private theorem tendsto_relative_polarization {x : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) (u : M.F) :
    Tendsto (fun d ↦ (dist (x d) (V d) ^ 2 + radialNorm u ^ 2 - commonRayDistance (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (conePairing (T.low x) (T.gradedTarget.actOnFiltration2 u))) := by
  rw [conePairing, RankPreservingSubspaceMorphism.morphism_filtration_norm, T.embedding_eq_low_of_shift u]
  exact ((((tendsto_base_dist_to_low_norm T hx).pow 2).add_const _).sub
    ((tendsto_relative_dist_to_low T hx (shift_has_uniform_slope_tails V u)).pow 2)).div_const 2

theorem ultralimit_embedding_equivariant (g : Γ) (u : M.F) : T.b.actOnFiltration2 g (T.gradedTarget.actOnFiltration2 u) = T.gradedTarget.actOnFiltration2 (a.actOnFiltration2 g u) :=
  ValuedFiltration.ext (funext fun t ↦ T.action_commutes_with_subspace_embedding g Unit (u.step t))

theorem norm_sq_shift_eq_rank_difference {x : ℕ → M.F} (h : IsNonnegSquareIntegrable V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    radialNorm (T.low x) = r :=
  tendsto_nhds_unique (tendsto_base_dist_to_low_norm T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd ↦ hd.symm))

/-- An eventual lower bound for the centered pairing remains a lower bound in the relative ultralimit. -/
theorem le_low_pairing_of_eventual_bound {x : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ conePairing (x d) u - conePairing (V d) u) : r ≤ conePairing (T.low x) (T.gradedTarget.actOnFiltration2 u) :=
  ge_of_tendsto (tendsto_relative_polarization T hx u)
    ((h.filter_mono T.hU).mono fun d hd ↦ hd.trans (pairing_sub_le_relative_dist_bound (V d) (x d) u))

theorem low_mean_eq_eventual_mean_sub {x : ℕ → M.F} (h : IsNonnegSquareIntegrable V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).slopeMoment - (V d).slopeMoment = r) : (T.low x).slopeMoment = r := by
  have k : ∀ c : ℝ, T.gradedTarget.actOnFiltration2 (const c) = const c := fun c ↦ map_valuation_preserving_const _ _ _ c
  have hPairingConstantFormula : ∀ (z : M.F) (c : ℝ), conePairing z (const c) = c * z.slopeMoment := fun z c ↦ by
    rw [cone_pairing_comm, pairing_const_eq_mul_moment]
  have a1 := T.le_low_pairing_of_eventual_bound h (const 1) (r := r) (e.mono fun d hd ↦ by simp_all)
  have a2 :=
    T.le_low_pairing_of_eventual_bound h (const (-1)) (r := -r) (e.mono fun d hd ↦ by aesop)
  rw [k, cone_pairing_comm, pairing_const_eq_mul_moment] at a1 a2
  linarith

/-- If the base pairings eventually add under convolution, the embedding preserves the distance and convolution of the two filtrations. -/
theorem embedding_isometric_and_box_of_add {u u' : M.F} (h : ∀ᶠ d in atTop, conePairing (V d) (u ⊞₂ u') = conePairing (V d) u + conePairing (V d) u') :
    dist (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = dist u u' ∧
      T.gradedTarget.actOnFiltration2 (u ⊞₂ u') = T.gradedTarget.actOnFiltration2 u ⊞₂ T.gradedTarget.actOnFiltration2 u' := by
  have d1 : dist (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = dist u u' := by
    rw [T.embedding_eq_low_of_shift u, T.embedding_eq_low_of_shift u']
    exact tendsto_nhds_unique (tendsto_relative_dist_to_low T (shift_has_uniform_slope_tails V u) (shift_has_uniform_slope_tails V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd ↦ (relative_dist_shift_eq_of_pairing_add hd).symm))
  exact ⟨d1, T.gradedTarget.filtration_action_convolution (by simp [conePairing, RankPreservingSubspaceMorphism.morphism_filtration_norm, d1])⟩

theorem embedding_preserves_nnreal_smul (c : ℝ≥0) (u : M.F) : T.gradedTarget.actOnFiltration2 (c • u) = c • T.gradedTarget.actOnFiltration2 u := T.gradedTarget.filtration_morphism_smul c u

theorem relative_shift_dist_eq {x y : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) (hy : IsNonnegSquareIntegrable V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      conePairing (V d) (x d ⊞₂ y d) = conePairing (V d) (x d) + conePairing (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (tendsto_relative_dist_to_low T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd ↦ ((relative_dist_eq_of_pairing_add hd.1).trans hd.2).symm))

theorem low_dist_le_of_eventually_le {x y : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) (hy : IsNonnegSquareIntegrable V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (tendsto_relative_dist_to_low T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd ↦ (ray_dist_le_dist _ _ _).trans hd)

theorem low_eq_of_eventually_eq {x y : ℕ → M.F} (h : IsNonnegSquareIntegrable V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.low_dist_le_of_eventually_le h (h.congr e) (e.mono fun d hd ↦ by simp_all))

theorem normalized_embedding_box_shift {x y z : ℕ → M.F} (hx : IsNonnegSquareIntegrable V x) (hy : IsNonnegSquareIntegrable V y) (hz : IsNonnegSquareIntegrable V z)
    (h : ∀ᶠ d in atTop,
      conePairing (V d) (x d ⊞₂ y d) = conePairing (V d) (x d) + conePairing (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := tendsto_base_dist_to_low_norm T hx
  have tb := tendsto_base_dist_to_low_norm T hy
  have ev := h.filter_mono T.hU
  have hn : radialNorm (T.low x ⊞₂ T.low y) ^ 2 = radialNorm (T.low z) ^ 2 := by rw [radial_norm_sq_box, (tendsto_nhds_unique ((tendsto_base_dist_to_low_norm T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((tendsto_relative_dist_to_low T hx hy).pow 2) |>.congr' (ev.mono fun d hd ↦ by
          dsimp only
          rw [relative_dist_eq_of_pairing_add hd.1, dist_sq_of_box_eq_relative_shift hd.1 hd.2]))), conePairing]
                                                                                 ring
  refine (eq_box_of_norm_and_pairing_bounds ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, conePairing, conePairing]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg (le_of_tendsto_of_tendsto (tendsto_relative_dist_to_low T hz hx) tb
      (ev.mono fun d hd ↦ relative_dist_le_of_box_eq hd.2)) 2, pow_le_pow_left₀ dist_nonneg (le_of_tendsto_of_tendsto (tendsto_relative_dist_to_low T hz hy) ta
      (ev.mono fun d hd ↦ relative_dist_le_of_box_eq ((cone_box_comm _ _).trans hd.2))) 2]

theorem low_box_embedded_eq_low_box {x : ℕ → M.F} {u : M.F} (hx : IsNonnegSquareIntegrable V x) (hz : IsNonnegSquareIntegrable V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, conePairing (V d) (x d ⊞₂ u) = conePairing (V d) (x d) + conePairing (V d) u) :
    T.low x ⊞₂ T.gradedTarget.actOnFiltration2 u = T.low fun d => x d ⊞₂ u := by
  rw [T.embedding_eq_low_of_shift u]
  refine T.normalized_embedding_box_shift hx (shift_has_uniform_slope_tails V u) hz (h.mono fun d hd ↦ ?_)
  have r := box_ray_shifts_of_pairing_additive (V d) (x d) u hd 0 1
  simp at r
  refine ⟨?_, r⟩
  rw [r, pairing_left_box, hd, pairing_left_box]
  ring

/-- The ultralimit preserves an opposite pair and transports compatible fixed filtrations and compatible uniformly integrable sequences. -/
theorem ultralimit_preserves_opposite_pair {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ᶠ d in atTop, ValuedFiltration.IsSplitAlongFiltration n n' (V d)) :
    ValuedFiltration.IsOppositeFiltration (T.gradedTarget.actOnFiltration2 n) (T.gradedTarget.actOnFiltration2 n') ∧
    (∀ u, ValuedFiltration.IsSplitAlongFiltration n n' u → ValuedFiltration.IsSplitAlongFiltration (T.gradedTarget.actOnFiltration2 n) (T.gradedTarget.actOnFiltration2 n') (T.gradedTarget.actOnFiltration2 u)) ∧
    ∀ x, IsNonnegSquareIntegrable V x → (∀ᶠ d in atTop, ValuedFiltration.IsSplitAlongFiltration n n' (x d)) →
      ValuedFiltration.IsSplitAlongFiltration (T.gradedTarget.actOnFiltration2 n) (T.gradedTarget.actOnFiltration2 n') (T.low x) := by
  have h0 := h
  have opposite_pairs : IsOppositeFiltration (T.gradedTarget.actOnFiltration2 n) (T.gradedTarget.actOnFiltration2 n') := by
    have g := (T.embedding_isometric_and_box_of_add (u := n) (u' := n') (hk.mono fun d hd ↦ ?_)).2
    · show T.gradedTarget.actOnFiltration2 n ⊞₂ T.gradedTarget.actOnFiltration2 n' = 0
      rw [← g, h0, RankPreservingSubspaceMorphism.filtration_action_zero2]
    · rw [h0, (h.is_split_along_iff_pairing_sum_zero (V d)).1 hd]
      simp
  have low : ∀ x, IsNonnegSquareIntegrable V x → (∀ᶠ d in atTop, IsSplitAlongFiltration n n' (x d)) →
      IsSplitAlongFiltration (T.gradedTarget.actOnFiltration2 n) (T.gradedTarget.actOnFiltration2 n') (T.low x) := fun x hx hxk ↦ by
    rw [opposite_pairs.is_split_along_iff_pairing_sum_zero]
    refine le_antisymm (pairing_sum_nonpos_of_box_eq_zero opposite_pairs _)
      (ge_of_tendsto ((tendsto_relative_polarization T hx n).add (tendsto_relative_polarization T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd ↦ ?_))
    linarith [pairing_sub_le_relative_dist_bound (V d) (x d) n, pairing_sub_le_relative_dist_bound (V d) (x d) n',
      (h.is_split_along_iff_pairing_sum_zero _).1 hd.1, (h.is_split_along_iff_pairing_sum_zero _).1 hd.2]
  refine ⟨opposite_pairs, fun u hu ↦ ?_, low⟩
  rw [T.embedding_eq_low_of_shift u]
  exact low _ (shift_has_uniform_slope_tails V u) (hk.mono fun d hd ↦ h.is_split_along_box hu hd)

end EquivariantRelativeUltralimit
end

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

/-- Embeds natural numbers into the even coordinate indices. -/
def evenIndexEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simp_all⟩
/-- Embeds natural numbers into the odd coordinate indices. -/
def oddIndexEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simp_all⟩
/-- The finitely supported coordinate module over the residue ring at successor depth. -/
abbrev PrimePowerCoordinateModule (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
/-- The group of finitely supported linear automorphisms over the prime power residue ring. -/
abbrev PrimePowerFinitaryAut (p j : ℕ) := finitaryLinearAutomorphismGroup (ZMod (p ^ (j + 1)))
/-- Evaluates a finitely supported residue vector against the even coordinate functions. -/
abbrev evalEvenResidueVector (a : PrimePowerCoordinateModule p j) : DigitSampleSpace → ZMod (p ^ (j + 1)) := constraintProjection _ evenIndexEmbedding a
/-- The standard finitely supported basis vector in the prime power residue module. -/
abbrev residueBasisVector (l : ℕ) : PrimePowerCoordinateModule p j := Finsupp.single l 1
/-- Evaluates the given automorphism on a standard finitely supported basis vector. -/
abbrev basisImage (g : PrimePowerFinitaryAut p j) (l : ℕ) : PrimePowerCoordinateModule p j := g.1 (residueBasisVector l)
/-- The coordinate block obtained by transporting a singleton along the induced basis renaming. -/
def transformedCoordinateBlock (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (l : ℕ) : DigitBlock := ⟨asymptoticSlope _ ι g, {digitCoordinate (p ^ (j + 1)) (ι l)}⟩
def assembledFiltration (W : PrimeFiberFilteredSystem p) (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) : W.M.F :=
  finsetBoxFold β.support fun l => realizeFiltration ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) (β l)
/-- Convolves the lifted filtrations associated with the selected transformed even basis coordinates. -/
def basisFiltrationSum (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) : W.M.F :=
  finsetBoxFold s fun l => G.up (j + 1) (evalEvenResidueVector (basisImage g l))
/-- Convolves the lifted filtrations of the standard even coordinates below the given cutoff. -/
def baseFiltrationAtDepth (G : PrimePowerFiltration W j) (d : ℕ) : W.M.F := basisFiltrationSum G 1 (Finset.range d)
/-- A renaming adds each selected odd coordinate to its even partner and fixes the selected odd coordinates. -/
def IsPrimePowerRangeShear (p j d : ℕ) (σ : DigitRenamingGroup) : Prop :=
  Renaming σ.1 (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d ∪ prefixDigitCoordinates (p ^ (j + 1)) oddIndexEmbedding d) ∧ ∀ l < d,
    renameDigits σ (tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding l)) =
      (fun ω => tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding l) ω + tensorFunctional (p ^ (j + 1)) (oddIndexEmbedding l) ω) ∧
    renameDigits σ (tensorFunctional (p ^ (j + 1)) (oddIndexEmbedding l)) = tensorFunctional (p ^ (j + 1)) (oddIndexEmbedding l)
/-- The filtration has finite coordinate support avoiding every odd coordinate at the current residue level. -/
def HasSupportOffOddCoordinates (p j : ℕ) (u : W.M.F) : Prop := ∃ I, IsFixedOffCoordinates I u ∧ ∀ l, digitCoordinate (p ^ (j + 1)) (oddIndexEmbedding l) ∉ I
/-- The filtration has finite support outside the current prime power residue coordinate family. -/
def HasSupportOffResidueCoordinates (p j : ℕ) (u : W.M.F) : Prop := ∃ I, IsFixedOffCoordinates I u ∧ ∀ l, digitCoordinate (p ^ (j + 1)) l ∉ I
/-- The input depends on finitely many coordinates outside the current residue coordinate family. -/
def DependsOffResidueCoordinates (p j : ℕ) {Δ : Type} (Z : DigitSampleSpace → Δ) : Prop :=
  ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ ∀ l, digitCoordinate (p ^ (j + 1)) l ∉ I
/-- An element avoids odd coordinates, is compatible with the even coordinate block, and becomes invariant under its shear after adjoining the prescribed odd model. -/
def IsShearCompatible (d : ℕ) (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  HasSupportOffOddCoordinates p j u ∧
    ValuedFiltration.IsSplitAlongFiltration ((DigitBlock.replicatedSupport (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)).top W) (digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) u ∧
    ∀ σ, IsPrimePowerRangeShear p j d σ → σ • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) = u ⊞₂ assembledFiltration W oddIndexEmbedding g β
/-- A filtration is eventually shear matched when it eventually satisfies the shear condition and its base pairing equals that of its signed model. -/
def IsEventuallyShearMatched (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, IsShearCompatible d g β u ∧ conePairing (baseFiltrationAtDepth G d) u = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β)
/-- The closure of filtrations that eventually satisfy the matching condition for some signed coefficient vector. -/
def shearMatchedClosure (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) : Set W.M.F := closure {u | ∃ β, IsEventuallyShearMatched G g β u}
/-- The renamings induced on even coordinates by finitary residue automorphisms define a ranked subspace system action. -/
theorem exists_even_basis_action (W : PrimeFiberFilteredSystem p) (j : ℕ) :
    ∃ a : SubspaceSystemAction (PrimePowerFinitaryAut p j) W.M, ∀ g y, a.actOnFiltration2 g y = asymptoticSlope _ evenIndexEmbedding g • y :=
  ⟨⟨W.act.pullbackTensorValuation _, fun _ ↦ W.subspace_action_preserves_rank _⟩, fun _ _ ↦ rfl⟩
/-- The action of prime power finitary automorphisms on the special fiber system through the even coordinate embedding. -/
def evenBasisAction (W : PrimeFiberFilteredSystem p) (j : ℕ) : SubspaceSystemAction (PrimePowerFinitaryAut p j) W.M := (exists_even_basis_action W j).choose
theorem even_basis_action_apply (g : PrimePowerFinitaryAut p j) (y : W.M.F) : (evenBasisAction W j).actOnFiltration2 g y = asymptoticSlope _ evenIndexEmbedding g • y :=
  (exists_even_basis_action W j).choose_spec g y
end

section
namespace CoordinateShears
open Finset DigitProbabilityLemmas ZMod Equiv Finsupp
open Filter
open scoped BigOperators
variable {q : ℕ} {Γ Δ : Type}

theorem rename_digits_mul (g g' : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : renameDigits (g * g') Z = renameDigits g (renameDigits g' Z) := rfl

theorem digit_coordinate_eq_iff_copy_eq {a b : ℕ} : digitCoordinate q a = digitCoordinate q b ↔ a = b := by grind [digitCoordinate]

theorem even_index_ne_odd_index (a b : ℕ) : evenIndexEmbedding a ≠ oddIndexEmbedding b := by change 2 * a ≠ 2 * b + 1
                                                                                             omega

theorem mem_coordinate_range_iff {ι : ℕ ↪ ℕ} {d : ℕ} {n : RichIndex} :
    n ∈ prefixDigitCoordinates q ι d ↔ ∃ l < d, digitCoordinate q (ι l) = n := by
  simp [prefixDigitCoordinates]

theorem odd_coord_not_mem_even_range (d l : ℕ) : digitCoordinate q (oddIndexEmbedding l) ∉ prefixDigitCoordinates q evenIndexEmbedding d := fun h ↦ by
  obtain ⟨m, -, e⟩ := mem_coordinate_range_iff.1 h
  exact even_index_ne_odd_index m l (digit_coordinate_eq_iff_copy_eq.1 e)

private theorem even_coord_not_mem_odd_range (d l : ℕ) : digitCoordinate q (evenIndexEmbedding l) ∉ prefixDigitCoordinates q oddIndexEmbedding d := fun h ↦ by
  obtain ⟨m, -, e⟩ := mem_coordinate_range_iff.1 h
  exact even_index_ne_odd_index l m (digit_coordinate_eq_iff_copy_eq.1 e).symm

theorem initial_coordinate_supports_disjoint {ι : ℕ ↪ ℕ} {I : Finset RichIndex} (h : ∀ l, digitCoordinate q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (prefixDigitCoordinates q ι d) :=
  disjoint_right.2 fun _ hn ↦ by obtain ⟨l, -, rfl⟩ := mem_coordinate_range_iff.1 hn
                                 simp_all

theorem even_odd_coordinate_ranges_disjoint (d d' : ℕ) : Disjoint (prefixDigitCoordinates q evenIndexEmbedding d) (prefixDigitCoordinates q oddIndexEmbedding d') :=
  initial_coordinate_supports_disjoint (odd_coord_not_mem_even_range d) d'

theorem coordinate_dependsOn_of_mem {I : Finset RichIndex} {l : ℕ} (h : digitCoordinate q l ∈ I) : DependsOn (tensorFunctional q l)
    (I : Set RichIndex) :=
  fun _ _ e ↦ by grind [tensorFunctional]

/-- Renamings supported on the same coordinate set are equal when they agree on the coordinate functions covering that set. -/
theorem renaming_eq_of_coordinate_eq (hq : 2 ≤ q) {g g' : DigitRenamingGroup} {I : Finset RichIndex} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, digitCoordinate q l = n ∧ renameDigits g (tensorFunctional q l) = renameDigits g' (tensorFunctional q l)) : g = g' := by
  refine Subtype.ext (symm_bijective.injective (Equiv.ext fun ω ↦ funext fun n ↦ ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, hl⟩ := h n hn
    have lt : ∀ ω : DigitSampleSpace, _ := fun ω ↦ (ω (digitCoordinate q l)).2.trans_eq (Nat.sub_add_cancel hq)
    simpa only [Function.comp, tensorFunctional, natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt _), Fin.val_inj] using congrFun hl ω
  · rw [HasSpliceSupportBounds.complCoordPartition_iff.1 ((RenamingPerm.renaming_symm hg).1 ω) n hn,
      HasSpliceSupportBounds.complCoordPartition_iff.1 ((RenamingPerm.renaming_symm hg').1 ω) n hn]

theorem joint_uniform_swap [Fintype Γ] [Fintype Δ] {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ}
    (h : IsLocallyUniform (commonRefinement A B)) : IsLocallyUniform (commonRefinement B A) :=
  locally_uniform_comp_equiv h (prodComm Γ Δ)

theorem joint_uniform_add_left [Fintype Γ] [AddCommGroup Γ] {A B : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement A B)) :
    IsLocallyUniform (commonRefinement (fun ω => A ω + B ω) B) :=
  locally_uniform_comp_equiv h
    ((Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl _) Equiv.addRight).trans (Equiv.prodComm _ _)))


def both (q : ℕ) (s : Finset ℕ) : Finset RichIndex :=
  (s.image fun l ↦ digitCoordinate q (evenIndexEmbedding l)) ∪ s.image fun l ↦ digitCoordinate q (oddIndexEmbedding l)

theorem mem_both_coords_iff {s : Finset ℕ} {n : RichIndex} :
    n ∈ both q s ↔ ∃ l ∈ s, digitCoordinate q (evenIndexEmbedding l) = n ∨ digitCoordinate q (oddIndexEmbedding l) = n := by
  simp [both, and_or_left, exists_or]

theorem rename_coord_eq_self_off_support {g : DigitRenamingGroup} {I : Finset RichIndex} (hg : Renaming g.1 I) {l : ℕ}
    (h : digitCoordinate q l ∉ I) :
    renameDigits g (tensorFunctional q l) = tensorFunctional q l :=
  Renaming.rename_eq_of_disjoint_support hg (disjoint_singleton_right.2 h)
      (coordinate_dependsOn_of_mem (mem_singleton_self _))

private theorem parity_ranges_subset_both_coords (d : ℕ) :
    prefixDigitCoordinates q evenIndexEmbedding d ⊆ both q (Finset.range d) ∧ prefixDigitCoordinates q oddIndexEmbedding d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := mem_coordinate_range_iff.1 hn <;>
    exact mem_both_coords_iff.2 ⟨l, by simpa using hl, by simp⟩

/-- A coordinate shear adds each indicated odd coordinate to its even partner and fixes the odd partners. -/
def IsCoordinateShear (q : ℕ) (s : Finset ℕ) (σ : DigitRenamingGroup) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  renameDigits σ (tensorFunctional q (evenIndexEmbedding l)) = (fun ω => tensorFunctional q (evenIndexEmbedding l) ω + tensorFunctional q (oddIndexEmbedding l) ω) ∧
    renameDigits σ (tensorFunctional q (oddIndexEmbedding l)) = tensorFunctional q (oddIndexEmbedding l)

theorem prime_power_range_shear_iff {p j d : ℕ} {σ : DigitRenamingGroup} :
    IsPrimePowerRangeShear p j d σ ↔ IsCoordinateShear (p ^ (j + 1)) (Finset.range d) σ := by
  have e : prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d ∪ prefixDigitCoordinates (p ^ (j + 1)) oddIndexEmbedding d =
      both (p ^ (j + 1)) (range d) := rfl
  simp [IsPrimePowerRangeShear, IsCoordinateShear, e]

theorem even_odd_coordinate_pair_uniform [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    IsLocallyUniform (commonRefinement (fun ω (l : s) => tensorFunctional q (evenIndexEmbedding l) ω) fun ω (l : s) => tensorFunctional q (oddIndexEmbedding l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (evenIndexEmbedding ·) (oddIndexEmbedding ·),
    (evenIndexEmbedding.injective.comp Subtype.val_injective).sumElim (oddIndexEmbedding.injective.comp Subtype.val_injective)
      (even_index_ne_odd_index · ·)⟩
  exact locally_uniform_comp_equiv (uniform_of_distinct_digit_coordinates hq i) (sumArrowEquivProdArrow _ _ _)

/-- The linear map transferring selected even coefficients into their corresponding odd coordinates. -/
private def shearDelta (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem shear_delta_apply_eq_sum {s : Finset ℕ} x :
    shearDelta q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [shearDelta]

private theorem shear_delta_sq_apply_zero {s : Finset ℕ} x : shearDelta q s (shearDelta q s x) = 0 := by
  simp [shear_delta_apply_eq_sum, show ∀ a b, 2 * a + 1 ≠ 2 * b by omega]

private theorem shear_delta_single_eq_zero_of_off_even {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    shearDelta q s (Finsupp.single m 1) = 0 := by
  rw [shear_delta_apply_eq_sum]
  simp_all

private theorem shear_delta_apply_even_single {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    shearDelta q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [shear_delta_apply_eq_sum,
    Finset.sum_eq_single l (fun b _ hb ↦ by simp_all) (absurd hl)]
  simp

/-- The finitary automorphism given by the identity plus the square zero coordinate transfer map. -/
private def finiteShearAut (q : ℕ) (s : Finset ℕ) : finitaryLinearAutomorphismGroup (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + shearDelta q s) (1 - shearDelta q s)
    (by ext
        simp [shear_delta_sq_apply_zero]) (by ext
                                              simp [shear_delta_sq_apply_zero]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn ↦ by
      simp [shear_delta_single_eq_zero_of_off_even (s := s) (m := n) fun l hl ↦ by
        have := Finset.le_sup (f := id) hl
        grind]⟩⟩

private theorem shear_equiv_apply {s : Finset ℕ} x :
    (finiteShearAut q s).1 x = x + shearDelta q s x := rfl

/-- Every finite set of coordinate pairs admits a renaming with the prescribed shear action. -/
theorem exists_coordinate_shear [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, IsCoordinateShear q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := finiteShearAut q s
  let T := s.image (2 * ·) ∪ s.image (2 * · + 1)
  have hc : ∀ m, tensorFunctional q m = _ := fun m ↦ (digit_linear_form_single_one ι m).symm
  have hT : T.image (digitCoordinate q <| ι ·) ⊆ both q s := by
    simp only [T, image_union, image_image]
    rfl
  refine ⟨asymptoticSlope q ι g, Renaming.mono (finitary_renaming_on_support_union ι hq (fun m hm ↦ by
    rw [shear_equiv_apply, shear_delta_single_eq_zero_of_off_even fun l hl e ↦ hm (by aesop), add_zero])) (union_subset hT
    ((image_subset_image (biUnion_subset.2 (fun m hm ↦ by
    rcases mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := mem_image.1 h
    · rw [shear_equiv_apply, shear_delta_apply_even_single hl]
      refine support_add.trans (union_subset ?_ ?_) <;>
        refine support_single_subset.trans (singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [shear_equiv_apply, shear_delta_single_eq_zero_of_off_even (m := 2 * l + 1) fun _ _ ↦ by omega, add_zero]
      exact support_single_subset.trans (singleton_subset_iff.2 hm)))).trans hT)),
    fun l hl ↦ ⟨?_, ?_⟩⟩
  · rw [hc (evenIndexEmbedding l), finitary_rename_digit_linear_form ι hq, show evenIndexEmbedding l = 2 * l from rfl, shear_equiv_apply,
      shear_delta_apply_even_single hl, hom_eval_add,
      digit_linear_form_single_one, digit_linear_form_single_one]
    rfl
  · rw [hc (oddIndexEmbedding l), finitary_rename_digit_linear_form ι hq, show oddIndexEmbedding l = 2 * l + 1 from rfl, shear_equiv_apply,
      shear_delta_single_eq_zero_of_off_even (m := 2 * l + 1) fun l' _ ↦ by omega, add_zero, digit_linear_form_single_one]

namespace IsCoordinateShear

variable {s : Finset ℕ} {σ : DigitRenamingGroup}

theorem shear_even_vector_eval (h : IsCoordinateShear q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    renameDigits σ (constraintProjection q evenIndexEmbedding a) = fun ω => constraintProjection q evenIndexEmbedding a ω + constraintProjection q oddIndexEmbedding a ω := by
  funext ω
  simp only [constraintProjection, sum, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun l hl ↦ congrArg (_ * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem shear_odd_vector_eval_eq_self (h : IsCoordinateShear q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    renameDigits σ (constraintProjection q oddIndexEmbedding a) = constraintProjection q oddIndexEmbedding a := by
  funext ω
  exact sum_congr rfl fun l hl ↦ congrArg (_ * ·) (congrFun (h.2 l (ha hl)).2 ω)

end IsCoordinateShear

theorem basis_renaming_apply_coordinate (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : finitaryLinearAutomorphismGroup (ZMod q)) (l : ℕ) :
    renameDigits (asymptoticSlope q ι g) (tensorFunctional q (ι l)) = constraintProjection q ι (g.1 (Finsupp.single l 1)) := by
  rw [← digit_linear_form_single_one ι l, finitary_rename_digit_linear_form ι hq]

/-- A finite range shear commutes with simultaneous even and odd copies of a basis change supported in its range. -/
theorem IsCoordinateShear.shear_commutes_with_diag_basis_change (hq : 2 ≤ q) {d : ℕ} {σ : DigitRenamingGroup} (h : IsCoordinateShear q (Finset.range d) σ)
    {g : finitaryLinearAutomorphismGroup (ZMod q)}
    (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : σ * (asymptoticSlope q evenIndexEmbedding g * asymptoticSlope q oddIndexEmbedding g) = asymptoticSlope q evenIndexEmbedding g * asymptoticSlope q oddIndexEmbedding g * σ := by
  have hE := finitary_renaming_on_prefix_support evenIndexEmbedding hq hg
  have hO := finitary_renaming_on_prefix_support oddIndexEmbedding hq hg
  have hEvenActionFixesOddBasis := fun l hl ↦
    Renaming.rename_eq_of_disjoint_support hE (even_odd_coordinate_ranges_disjoint d d) (digit_linear_form_depends_on_prefix oddIndexEmbedding (hg.2 l hl))
  have hDiagonalRenamingSupport := Renaming.mul (hE.mono (parity_ranges_subset_both_coords d).1) (hO.mono (parity_ranges_subset_both_coords d).2)
  refine renaming_eq_of_coordinate_eq hq (Renaming.mul h.1 hDiagonalRenamingSupport) (Renaming.mul hDiagonalRenamingSupport h.1) fun n hn ↦ ?_
  obtain ⟨l, hl, rfl | rfl⟩ := mem_both_coords_iff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [rename_digits_mul] <;>
    have hl' := mem_range.1 hl
  · have vadd : ∀ {k} {Z Z' : DigitSampleSpace → ZMod q},
        renameDigits k (fun ω ↦ Z ω + Z' ω) = fun ω ↦ renameDigits k Z ω + renameDigits k Z' ω := rfl
    rw [rename_coord_eq_self_off_support hO (even_coord_not_mem_odd_range d _), basis_renaming_apply_coordinate hq, h.shear_even_vector_eval (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, rename_coord_eq_self_off_support hO (even_coord_not_mem_odd_range d _), basis_renaming_apply_coordinate
        hq, basis_renaming_apply_coordinate hq,
      hEvenActionFixesOddBasis l hl']
  · rw [basis_renaming_apply_coordinate hq, hEvenActionFixesOddBasis l hl', h.shear_odd_vector_eval_eq_self (hg.2 l hl'), (h.2 l hl).2, basis_renaming_apply_coordinate hq,
      hEvenActionFixesOddBasis l hl']

/-- A finite mirror renaming intertwines supported even and odd basis actions and transports both ends of each selected coordinate block. -/
theorem exists_mirror_intertwining_renaming (hq : 2 ≤ q) (d : ℕ) : ∃ τ : DigitRenamingGroup,
    (∀ g : finitaryLinearAutomorphismGroup (ZMod q), finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d → τ * asymptoticSlope q evenIndexEmbedding g = asymptoticSlope q oddIndexEmbedding g * τ) ∧ ∀ l < d,
      (coordPartition {digitCoordinate q (evenIndexEmbedding l)}).move τ.1 = coordPartition {digitCoordinate q (oddIndexEmbedding l)} ∧
        (complCoordPartition {digitCoordinate q (evenIndexEmbedding l)}).move τ.1 = complCoordPartition {digitCoordinate q (oddIndexEmbedding l)} := by
  have hf : ∀ k, Function.Involutive fun m ↦ if k = q - 2 ∧ m < 2 * d then m + 1 - 2 * (m % 2) else m :=
    fun k m ↦ by grind
  let t := fun k ↦ (hf k).toPerm _
  have inv : ∀ n, permuteDigitIndex t (permuteDigitIndex t n) = n := fun n ↦ Prod.ext rfl (hf n.1 n.2)
  have hp : ∀ l < d, permuteDigitIndex t (digitCoordinate q (evenIndexEmbedding l)) = digitCoordinate q (oddIndexEmbedding l) ∧
      permuteDigitIndex t (digitCoordinate q (oddIndexEmbedding l)) = digitCoordinate q (evenIndexEmbedding l) := fun l hl ↦ by
    refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_⟩ <;> simp [permuteDigitIndex, t, digitCoordinate,
      show evenIndexEmbedding l = 2 * l from rfl, show oddIndexEmbedding l = 2 * l + 1 from rfl, hl] <;> (try split_ifs) <;> omega
  have hτ : Renaming (digitCoordinatePermutation t) (both q (range d)) :=
    renaming_of_coordinate_involution inv fun n hn ↦ Prod.ext rfl (if_neg fun h ↦ hn (mem_both_coords_iff.2
      ((Nat.even_or_odd' n.2).imp fun k e ↦ ⟨by grind, e.imp (Prod.ext h.1.symm ·.symm) (Prod.ext h.1.symm ·.symm)⟩)))
  let τ : DigitRenamingGroup := ⟨digitCoordinatePermutation t, _, hτ⟩
  have hLimitPreservesCompatibility : ∀ l < d, renameDigits τ (tensorFunctional q (evenIndexEmbedding l)) = tensorFunctional q (oddIndexEmbedding l) := fun l hl ↦
    (congrArg (tensorFunctional q ·.2) (hp l hl).1 :)
  have hMirrorOddToEven : ∀ l < d, renameDigits τ (tensorFunctional q (oddIndexEmbedding l)) = tensorFunctional q (evenIndexEmbedding l) := fun l hl ↦
    (congrArg (tensorFunctional q ·.2) (hp l hl).2 :)
  have key : ∀ {a b : DigitSampleSpace} {x y}, x = y → (a x = b x ↔ a y = b y) := by aesop
  refine ⟨τ, fun g hg ↦ ?_, fun l hl ↦ ⟨?_, ?_⟩⟩
  · have hE := finitary_renaming_on_prefix_support evenIndexEmbedding hq hg
    have hO := finitary_renaming_on_prefix_support oddIndexEmbedding hq hg
    refine renaming_eq_of_coordinate_eq hq (Renaming.mul hτ (hE.mono (parity_ranges_subset_both_coords d).1)) (Renaming.mul (hO.mono (parity_ranges_subset_both_coords d).2) hτ)
      fun n hn ↦ ?_
    obtain ⟨l, hl, rfl | rfl⟩ := mem_both_coords_iff.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [rename_digits_mul] <;>
      have hl' := mem_range.1 hl
    · rw [hLimitPreservesCompatibility l hl', basis_renaming_apply_coordinate hq, basis_renaming_apply_coordinate hq]
      funext ω
      exact sum_congr rfl fun m hm ↦ congrArg (_ * ·) (congrFun (hLimitPreservesCompatibility m (mem_range.1 (hg.2 l hl' hm))) ω)
    · rw [hMirrorOddToEven l hl', rename_coord_eq_self_off_support hE (odd_coord_not_mem_even_range d l), hMirrorOddToEven l hl',
        rename_coord_eq_self_off_support hO (even_coord_not_mem_odd_range d l)]
  · ext a b
    simp [HasSpliceSupportBounds.partition_move_iff, HasSpliceSupportBounds.coordPartition_iff]
    exact key (hp l hl).1
  · ext a b
    simp [HasSpliceSupportBounds.partition_move_iff, HasSpliceSupportBounds.complCoordPartition_iff]
    exact ⟨fun H n hn ↦ (key (inv n)).1 (H (permuteDigitIndex t n) fun h' ↦ hn ((inv n).symm.trans (by simp_all))),
      fun H n hn ↦ H (permuteDigitIndex t n) fun h' ↦ hn ((inv n).symm.trans (by simp_all))⟩
end CoordinateShears
end

end Shukta.DigitFiltrations
end
end
end
public section

namespace Shukta.PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears
open DigitFiltrations DigitProbabilityLemmas Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {R : Type} [CommRing R] [Fintype R] {E : σ → DigitSampleSpace → R}

theorem joint_uniform_add_left (hE : IsLocallyUniform fun ω δ ↦ E δ ω) (hSideCondition : α ≠ γ) {β} (hβ : IsUnit β) χ :
    IsLocallyUniform fun ω δ ↦ update E α (fun ω ↦ β * E α ω + χ * E γ ω) δ ω := by
  -- the shear `x ↦ update x α (β * x α + χ * x γ)` has a left inverse, so it is a bijection of the finite type `σ → R`
  convert locally_uniform_comp_equiv hE (.ofLeftInverseOfCardLE le_rfl
    (fun x ↦ update x α (β * x α + χ * x γ)) (fun y ↦ update y α (hβ.unit⁻¹ * (y α - χ * y γ)))
    fun _ ↦ by simp [← mul_assoc, hSideCondition.symm])
  simp [update_apply, ite_apply]
end Shukta.PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears
end
@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.CoordinateShears

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : PrimePowerFinitaryAut p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem two_le_residue_prime (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

/-- Evaluates the transformed basis vector against the coordinates selected by the embedding. -/
abbrev transformedBasisCoordinate ι (g : PrimePowerFinitaryAut p j) l := constraintProjection _ ι (basisImage g l)

private theorem transformed_coord_eq_rename_standard ι (g : PrimePowerFinitaryAut p j) l :
    transformedBasisCoordinate ι g l = renameDigits (asymptoticSlope _ ι g) (tensorFunctional _ (ι l)) :=
  (basis_renaming_apply_coordinate (two_le_residue_prime p j) ι g l).symm

private theorem modular_digit_eq_iff_coordinate_eq m ω ω' :
    tensorFunctional (p ^ (j + 1)) m ω = tensorFunctional _ m ω' ↔ ω (digitCoordinate (p ^ (j + 1)) m) = ω' (digitCoordinate _ m) := by
  have lt : ∀ ω : DigitSampleSpace, (ω (digitCoordinate (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω ↦ (ω _).2.trans_eq (Nat.sub_add_cancel (two_le_residue_prime p j))
  rw [tensorFunctional, tensorFunctional, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem coord_family_dependsOn_image q (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) ↦ tensorFunctional q (ι l) ω) ↑(s.image fun l ↦ digitCoordinate q (ι l)) := by
  intro x y h
  funext l
  exact congrArg (fun n : ℕ ↦ (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem transformed_basis_family_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) {σ} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsLocallyUniform fun ω α ↦ transformedBasisCoordinate ι g (i α) ω := by
  convert (IsLocallyUniform.renameDigits (uniform_of_distinct_digit_coordinates (two_le_residue_prime p j) (i.trans ι)) (asymptoticSlope _ ι g)) using 1
  funext ω α
  exact congrFun (transformed_coord_eq_rename_standard ι g (i α)) ω

theorem transformed_basis_subfamily_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) : IsLocallyUniform fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω :=
  transformed_basis_family_uniform ι g (Function.Embedding.subtype _)

theorem transformed_basis_coordinate_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (l : ℕ) : IsLocallyUniform (transformedBasisCoordinate ι g l) :=
  (locally_uniform_pi_iff.1 (transformed_basis_family_uniform ι g (Function.Embedding.punit l))).1 ()

theorem transformed_block_is_coordinate ι (g : PrimePowerFinitaryAut p j) l : (transformedCoordinateBlock ι g l).Is (transformedBasisCoordinate ι g l) := by
  have h := modular_digit_realizes_singleton_block (two_le_residue_prime p j) (ι l)
  unfold DigitBlock.Is at h ⊢
  rw [transformed_coord_eq_rename_standard, ker_rename_digits, h]
  rfl

theorem rename_transformed_coord_eq_mul (g' : PrimePowerFinitaryAut p j) l : renameDigits (asymptoticSlope _ ι g') (transformedBasisCoordinate ι g l) = transformedBasisCoordinate ι (g' * g) l :=
  finitary_rename_digit_linear_form ι (two_le_residue_prime p j) g' _

theorem transformed_disjoint_subfamilies_indep ι (g : PrimePowerFinitaryAut p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω) fun ω (l : t) ↦ transformedBasisCoordinate ι g l ω := by
  convert (Indep.renameDigits (indep_of_disjoint_coordinate_support (coord_family_dependsOn_image (p ^ (j + 1)) ι s)
    (coord_family_dependsOn_image (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e ↦ ι.injective (digit_coordinate_eq_iff_copy_eq.1 e)).2 h))
    (asymptoticSlope _ ι g)) using 1 <;> funext ω l <;> exact congrFun (transformed_coord_eq_rename_standard ι g l) ω

theorem basis_renaming_fixes_away {I : Finset RichIndex} {z : W.M.F} (h : IsFixedOffCoordinates I z)
    (hI : ∀ l, digitCoordinate (p ^ (j + 1)) (ι l) ∉ I) (g : PrimePowerFinitaryAut p j) : asymptoticSlope _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).exists
  refine h _ _ (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hn) (Finset.disjoint_left.2 fun a ha hb ↦ ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb
  simp_all

theorem block_supported_in_basis_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {l} (hl : l < d) {z : W.M.F} (h : (transformedCoordinateBlock ι g l).IsFinitelySupportedSubspace z) :
    IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d) z := by
  simpa using IsFixedOffCoordinates.renaming (IsFixedOffCoordinates.mono (I := {digitCoordinate (p ^ (j + 1)) (ι l)}) (y := (asymptoticSlope _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (mem_coordinate_range_iff.2 ⟨l, hl, rfl⟩))) (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hg)

def IsWeightStable (W : PrimeFiberFilteredSystem p) (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) :=
  {z | ∀ l, MetricCone.FlatLocus ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) z}

theorem basis_compatible_set_is_cone : IsBoxCone (IsWeightStable W ι g) := by
  have o l := DigitBlock.opposite_pairs (W := W) (transformedCoordinateBlock ι g l)
  refine ⟨fun l ↦ by simp [MetricCone.FlatLocus], fun c z hz l ↦ ?_,
    fun x hx y hy l ↦ ?_⟩
  · exact (o l).is_split_along_iff_flat_locus.1 ((o l).is_split_along_smul ((o l).is_split_along_iff_flat_locus.2 (hz l)) c)
  · exact (o l).is_split_along_iff_flat_locus.1
      ((o l).is_split_along_box ((o l).is_split_along_iff_flat_locus.2 (hx l)) ((o l).is_split_along_iff_flat_locus.2 (hy l)))

private theorem rename_coordinate_complement_eq_self {a : DigitRenamingGroup} {I} (h : Renaming a.1 I) :
    a • digitSupportComplement W I = digitSupportComplement W I :=
  (DigitBlock.block_complement_eq_of_support_eq (B := ⟨a, I⟩) (B' := DigitBlock.replicatedSupport I) h.renaming_fixes_coord_and_compl.2).trans (one_smul _ _)

open DigitProbabilityLemmas Equiv in
theorem rename_preserves_coordinate_opposites {a : DigitRenamingGroup} {I} (h : Renaming a.1 I) :
    a • kernelPartitionFiltration W (restrictDigitCoordinates I) = kernelPartitionFiltration W (restrictDigitCoordinates I) ∧ a • digitSupportComplement W I = digitSupportComplement W I := by
  refine ⟨?_, rename_coordinate_complement_eq_self h⟩
  rw [smul_partitionFiltration a ⟨I, depends_on_restrict_digit_coordinates I⟩]
  refine partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ (depends_on_rename_of_renaming h (depends_on_restrict_digit_coordinates I))
    fun n hn ↦ congrFun e ⟨n, hn⟩) fun ω ω' hω ↦ ?_
  have := h.2 ((↑a : Perm DigitSampleSpace).symm ω) ((↑a : Perm DigitSampleSpace).symm ω') hω
  simpa

theorem smul_signed_filtration (a : DigitRenamingGroup) (n n' : W.M.F) b : a • realizeFiltration n n' b = realizeFiltration (a • n) (a • n') b := by
  unfold realizeFiltration
  rw [smul_box_eq, action_commutes_with_weight_smul, action_commutes_with_weight_smul]

open DigitBlock in
theorem smul_signed_basis_filtration (g' : PrimePowerFinitaryAut p j) : asymptoticSlope _ ι g' • assembledFiltration W ι g β = assembledFiltration W ι (g' * g) β := by
  unfold assembledFiltration
  rw [smul_finset_box_fold]
  refine finset_box_fold_congr_on fun l _ ↦ ?_
  have hB : transformedCoordinateBlock ι (g' * g) l = move (asymptoticSlope (p ^ (j + 1)) ι g') (transformedCoordinateBlock ι g l) := by
    simp [transformedCoordinateBlock, move]
  rw [hB, (move_block_filtration_pair _ _).1, (move_block_filtration_pair _ _).2, smul_signed_filtration]

theorem signed_basis_filtration_supported (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ Finset.range d) :
    IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d) (assembledFiltration W ι g β) := by
  have hc := (fixed_off_is_closed_cone (X := W.M.F) (prefixDigitCoordinates (p ^ (j + 1)) ι d)).1
  refine IsBoxCone.finsetBoxFold hc fun l hl ↦ ?_
  have hCoordinateBound := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := DigitBlock.finitely_supported_top (W := W) (transformedCoordinateBlock ι g l)
  exact hc.box _ (hc.smul _ _ (block_supported_in_basis_range hg hCoordinateBound ht)) _ (hc.smul _ _ (block_supported_in_basis_range hg hCoordinateBound hn))

open DigitBlock in
/-- A single mirror renaming transports every signed filtration whose basis change and coefficients are supported below the cutoff. -/
theorem exists_mirror_signed_filtration (W : PrimeFiberFilteredSystem p) (j d : ℕ) : ∃ τ : DigitRenamingGroup, ∀ (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ),
    finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d → β.support ⊆ Finset.range d → τ • assembledFiltration W evenIndexEmbedding g β = assembledFiltration W oddIndexEmbedding g β := by
  obtain ⟨τ, hc, hm⟩ := exists_mirror_intertwining_renaming (two_le_residue_prime p j) d
  refine ⟨τ, fun g β hg hβ ↦ ?_⟩
  unfold assembledFiltration
  rw [smul_finset_box_fold]
  refine finset_box_fold_congr_on fun l hl ↦ ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : move τ (transformedCoordinateBlock evenIndexEmbedding g l) = ⟨asymptoticSlope _ oddIndexEmbedding g * τ, {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding l)}⟩ := by
    simp [transformedCoordinateBlock, move, hc g hg]
  have ht : (move τ (transformedCoordinateBlock evenIndexEmbedding g l)).top W = (transformedCoordinateBlock oddIndexEmbedding g l).top W := by
    rw [hB]
    unfold top quadraticEnergyBound
    simp [transformedCoordinateBlock, ConstraintTerm.move_mul, h1]
  have hn : (move τ (transformedCoordinateBlock evenIndexEmbedding g l)).negateInput W = (transformedCoordinateBlock oddIndexEmbedding g l).negateInput W := by
    refine block_complement_eq_of_support_eq ?_
    rw [hB]
    unfold offBlockSetoid
    simp [transformedCoordinateBlock, ConstraintTerm.move_mul, h2]
  rw [smul_signed_filtration, ← (move_block_filtration_pair _ _).1, ← (move_block_filtration_pair _ _).2, ht, hn]

variable [W.IsDense]

private theorem supported_filtration_compatible_with_block {I : Finset RichIndex} {x} (h : IsFixedOffCoordinates I x) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) x :=
  (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.1 h.pairwise_split

private theorem disjoint_support_compatible_with_block {I J : Finset RichIndex} {x} (h : IsFixedOffCoordinates J x) (hd : Disjoint I J) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) x :=
  (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.1 fun t ↦ away_subspace_compatible_support_pair (h.complCoordPartition hd t)

omit [W.IsDense] in
private theorem compatible_of_inverse_smul_compatible (r : DigitRenamingGroup) {a b z : W.M.F} (hp : MetricCone.FlatLocus a b (r⁻¹ • z)) :
    MetricCone.FlatLocus (r • a) (r • b) z := by
  unfold MetricCone.FlatLocus at hp ⊢
  rw [← smul_inv_smul r z, pairing_smul_eq, pairing_smul_eq]
  simp_all

/-- A filtration lies in the compatible set when its inverse transport is supported away from each coordinate or entirely on that coordinate. -/
theorem mem_basis_compatible_of_support_pattern {I : Finset RichIndex} {z : W.M.F} (h : IsFixedOffCoordinates I ((asymptoticSlope _ ι g)⁻¹ • z))
    (hI : ∀ l, digitCoordinate (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {digitCoordinate (p ^ (j + 1)) (ι l)}) : z ∈ IsWeightStable W ι g := by
  intro l
  rw [DigitBlock.partition_filtration_eq_box_complement]
  apply compatible_of_inverse_smul_compatible
  rcases hI l with hn | hsub
  · exact disjoint_support_compatible_with_block h (Finset.disjoint_singleton_left.2 hn)
  · exact supported_filtration_compatible_with_block (IsFixedOffCoordinates.mono h hsub)

theorem mem_basis_compatible_of_block_support {m : ℕ} {z : W.M.F} (h : (transformedCoordinateBlock ι g m).IsFinitelySupportedSubspace z) : z ∈ IsWeightStable W ι g := by
  refine mem_basis_compatible_of_support_pattern (I := {digitCoordinate (p ^ (j + 1)) (ι m)}) h fun l ↦ ?_
  grind

theorem mem_basis_compatible_of_coord_fixed {m : ℕ} {z} (h : IsFixedOverVariable (transformedBasisCoordinate ι g m) z) : z ∈ IsWeightStable W ι g := by
  refine mem_basis_compatible_of_block_support (m := m) ?_
  have h' := IsFixedOverVariable.smul h (asymptoticSlope _ ι g)⁻¹
  rw [transformed_coord_eq_rename_standard, ← rename_digits_mul, inv_mul_cancel] at h'
  exact h'.fixed_off_of_depends_on (coordinate_dependsOn_of_mem (Finset.mem_singleton_self _))

theorem mem_basis_compatible_of_away {I : Finset RichIndex} {z : W.M.F} (h : IsFixedOffCoordinates I z)
    (hI : ∀ l, digitCoordinate (p ^ (j + 1)) (ι l) ∉ I) (g : PrimePowerFinitaryAut p j) : z ∈ IsWeightStable W ι g :=
  mem_basis_compatible_of_support_pattern (I := I) (by rwa [inv_smul_eq_iff.2 (basis_renaming_fixes_away h hI g).symm])
    fun l ↦ Or.inl (hI l)

theorem signed_coordinate_has_pairing_model (l : ℕ) (b : ℝ) :
    IsConvolutionModel (IsWeightStable W ι g) (realizeFiltration ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) b)
      fun z ↦ b * conePairing z ((transformedCoordinateBlock ι g l).top W) := by
  obtain ⟨h1, h2⟩ := DigitBlock.finitely_supported_top (W := W) (transformedCoordinateBlock ι g l)
  exact IsConvolutionModel.realizeFiltration basis_compatible_set_is_cone (mem_basis_compatible_of_block_support h1) (mem_basis_compatible_of_block_support h2) (fun z hz ↦ hz l) b

/-- The signed basis filtration realizes the coefficient weighted sum of coordinate pairings on the compatible set. -/
theorem signed_basis_has_sum_pairing_model (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) : IsConvolutionModel (IsWeightStable W ι g) (assembledFiltration W ι g β)
    fun z ↦ β.sum fun l b ↦ b * conePairing z ((transformedCoordinateBlock ι g l).top W) :=
  (IsConvolutionModel.finsetBoxFold basis_compatible_set_is_cone fun l _ ↦ signed_coordinate_has_pairing_model l (β l)).congr fun _ _ ↦ rfl

omit [W.IsDense] in
theorem signed_basis_filtration_zero : assembledFiltration W ι g 0 = 0 := by simp [assembledFiltration]

theorem signed_basis_filtration_add : assembledFiltration W ι g (β + β') = assembledFiltration W ι g β ⊞₂ assembledFiltration W ι g β' :=
  (signed_basis_has_sum_pairing_model ι g _).eq_of_same_limit_data (IsConvolutionModel.box basis_compatible_set_is_cone (signed_basis_has_sum_pairing_model ι g β) (signed_basis_has_sum_pairing_model ι g β'))
    fun z _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

theorem signed_basis_filtration_smul (c : ℝ≥0) : assembledFiltration W ι g ((c : ℝ) • β) = c • assembledFiltration W ι g β := by
  refine (signed_basis_has_sum_pairing_model ι g _).eq_of_same_limit_data (IsConvolutionModel.smul basis_compatible_set_is_cone (signed_basis_has_sum_pairing_model ι g β) c) fun z _ ↦ ?_
  rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  field_simp

theorem signed_basis_filtration_single l (b : ℝ) :
    assembledFiltration W ι g (Finsupp.single l b) = realizeFiltration ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) b :=
  (signed_basis_has_sum_pairing_model ι g _).eq_of_same_limit_data (signed_coordinate_has_pairing_model l b) fun z _ ↦ Finsupp.sum_single_index (zero_mul _)

theorem signed_basis_single_nonnegative l (c : ℝ≥0) :
    assembledFiltration W ι g (Finsupp.single l c) = c • kernelPartitionFiltration W (transformedBasisCoordinate ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := by simp
  rw [signed_basis_filtration_single, (transformed_block_is_coordinate ι g l).top]
  simp [realizeFiltration, h0]

/-- Signed sums with coefficients one and negative one give the transported full block and its complement. -/
theorem signed_basis_ones_and_neg_ones s :
    assembledFiltration W ι g (∑ l ∈ s, Finsupp.single l 1) =
        asymptoticSlope _ ι g • kernelPartitionFiltration W (restrictDigitCoordinates (s.image fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l))) ∧
      assembledFiltration W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        asymptoticSlope _ ι g • digitSupportComplement W (s.image fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : kernelPartitionFiltration W (restrictDigitCoordinates (∅ : Finset RichIndex)) = 0 := by
      rw [← partitionFiltration_const (W := W) ()]
      exact partitionFiltration_eq_of_mutual_factor (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦ rfl
    simp [h0, (by
      have := partition_and_support_complement_opposite (W := W) (∅ : Finset RichIndex)
      rwa [ValuedFiltration.IsOppositeFiltration, h0, box_zero_left] at this), digit_smul_zero, signed_basis_filtration_zero]
  | insert a s ha ih =>
    have hd : Disjoint {digitCoordinate (p ^ (j + 1)) (ι a)} (s.image fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h ↦ by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h
        exact ha (ι.injective (digit_coordinate_eq_iff_copy_eq.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, signed_basis_filtration_add, signed_basis_filtration_add, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, partition_union_eq_box_of_disjoint hd, complement_union_eq_box_of_disjoint hd, smul_box_eq, smul_box_eq,
      signed_basis_filtration_single, signed_basis_filtration_single]
    have hm : (-1 : ℝ).toNNReal = 0 := by simp
    simp [realizeFiltration, DigitBlock.partition_filtration_eq_box_complement, DigitBlock.negateInput, transformedCoordinateBlock, hm]

/-- For a basis change supported in the range, the signed sums with all coefficients one or negative one give the coordinate block endpoints. -/
theorem signed_basis_range_ones_and_neg_ones (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    assembledFiltration W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d)) ∧
    assembledFiltration W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) ι d) := by
  have hr := rename_preserves_coordinate_opposites (W := W) (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hg)
  exact ⟨(signed_basis_ones_and_neg_ones _).1.trans hr.1, (signed_basis_ones_and_neg_ones _).2.trans hr.2⟩

theorem signed_basis_sum_ones_eq_joint_full (s : Finset ℕ) :
    assembledFiltration W ι g (∑ l ∈ s, Finsupp.single l 1) = kernelPartitionFiltration W fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω := by
  rw [(signed_basis_ones_and_neg_ones s).1, smul_partitionFiltration _ ⟨_, DigitProbabilityLemmas.depends_on_restrict_digit_coordinates _⟩]
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' e ↦ funext fun n ↦ ?_) fun ω ω' e ↦ funext fun l ↦ ?_
  · obtain ⟨n, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp [transformed_coord_eq_rename_standard] at this ⊢
    exact (modular_digit_eq_iff_coordinate_eq _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l)) l.2⟩
    simp [transformed_coord_eq_rename_standard] at this ⊢
    exact (modular_digit_eq_iff_coordinate_eq _ _ _).2 this

end Shukta.DigitFiltrations.CoordinateShears
end
end
end
