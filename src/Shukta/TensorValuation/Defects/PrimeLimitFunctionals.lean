module

import Shukta.TensorValuation.Defects.LayerTransport
public import Shukta.TensorValuation.Defects.AdelicPrimeBounds

/-! Constructs prime breakpoint limit functionals and transfers conditional entropy estimates to their adelic gaps. -/

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
open FiltrationTransportLimits Fintype FiltrationMatrixInput
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem zero_transport_subgradient_empty_rows {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {J : FiltrationFunctional BinaryIndex} {φ : ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E)}
    (h : ∀ β, Tendsto (fun p ↦ normalizedFiltrationVal (φ p) (s.withShifts β) I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J (s.withShifts β)))) :
    ∃ sh w, IsTransportWeight s.v sh w ∧ IsSubgradientAt J s sh :=
  have h β : J (s.withShifts β) = 0 := tendsto_nhds_unique (h β) (by simp [normalized_val_eq_zero_of_empty_rows])
  have h0 : J s = 0 := h s.β
  ⟨0, 0, by constructor <;> simp, fun β ↦ by simp [h0, h β]⟩

theorem FiltrationLimitFamily.limit_degree_block_shift (Φ : FiltrationLimitFamily F I E) : HasBlockShiftDegreeLaw I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s₀ s' c hs hs'
  have key (s : FiltrationMatrixInput BinaryIndex ρ κ) c (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
      Φ.q (s.joinVal s') + card ρ * c ≤ Φ.q ((s.withShifts fun i ↦ s.β i + c).joinVal s') := by
    have hs := FiltrationValuationLaws.joinVal_input_valid hs hs'
    have hJ β := Φ.tendsto_normalized_val_to_limit (admissible_input_with_shifts hs β)
    rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
    obtain ⟨sh, w, hw, hg⟩ := zero_transport_subgradient_empty_rows hJ
    on_goal 2 =>
      obtain ⟨n, h⟩ := (eventually_height_two_and_window_card.mono fun p hp ↦
        exists_near_maximal_large_layer (Φ.Φ p) hs hp.2 (two_pos.trans_le hp.1) 0).choice
      obtain ⟨τ, h⟩ := h.choice
      obtain ⟨π, h⟩ := (h.mono fun p h ↦ (exists_coupling_of_nonzero_layer h.1.ne).imp fun _ ↦ And.intro h.1).choice
      obtain ⟨w, hw, hg, -⟩ := exists_transport_subgradient F hs _ Φ.le _ hJ (filtration_ultrafilter_le_filter h)
    all_goals
      clear hρ
      have h3 j := hw.row (.inl j)
      simp [hw.supp (.inl _) (.inr _) rfl] at h3
      simpa [← hw.col, hw.supp (.inr _) (.inl _) rfl, joinVal, initialIndicatorProfile, ← mul_sum, sum_comm (γ := κ), h3,
        withShifts, mul_comm] using hg (Sum.elim (fun i ↦ s.β i + c) s'.β)
  have := key (s₀.withShifts fun i ↦ s₀.β i + c) (-c) hs
  have := key _ c hs
  simp [withShifts] at *
  linarith

theorem FiltrationLimitFamily.bump_filtration_le_scaled_partition (Φ : FiltrationLimitFamily F I E) (Z : GaussianFiltrationModel F) : IsDegreeBoundedBy I E Φ.q (integralDegreeFunctional Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendsto_normalized_val_to_limit hs) ((Z.link s I E hs).mono_left filtration_ultrafilter_le_filter)
    ((eventually_height_two_and_window_card.filter_mono filtration_ultrafilter_le_filter).mono fun p hp ↦
      normalized_val_mono_on_integral hs hp.2 _ (Φ.le p))

variable (C : MinimalFlatValuationData) {ℓ : ℕ} (hℓ : ℓ.Prime)

/-- This is the prime defect functional at the breakpoint positions, using the ordinary flat functional at zero spread. -/
def primeBreakpointFunctional E (p : ℕ × ℕ) :=
  if h : 0 < Flat.halfSupportIntegral (breakpointPositions E p.2 p.1) then C.primeDefectFunctional hℓ _ h
  else fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1)

theorem prime_breakpoint_scale_eq_spread p : (primeBreakpointFunctional C hℓ E p).G = Flat.halfSupportIntegral (breakpointPositions E p.2 p.1) := by
  unfold primeBreakpointFunctional
  split_ifs
  exacts [rfl, C.F.flat_growth_eq_perimeter _]

theorem prime_breakpoint_exponent_eq_flat p S :
    (primeBreakpointFunctional C hℓ E p).g S = C.F.g fun v : S ↦ breakpointPositions E p.2 p.1 v := by
  unfold primeBreakpointFunctional
  split_ifs <;> rfl

theorem prime_breakpoint_val_le_flat_val p {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (primeBreakpointFunctional C hℓ E p).val T ≤ C.F.val (placeTensor T (breakpointPositions E p.2 p.1)) := by
  unfold primeBreakpointFunctional
  split_ifs with h
  exacts [stabilized_padic_value_le_integral_val hℓ (C.F.flat_growth_eq_perimeter _).le h (prime_gap_nonneg_on_test_tensors C hℓ _ le_rfl h) hT h0, le_rfl]

private theorem breakpoint_spread_pos_of_height_pos j {L} (hL : 0 < L) : 0 < Flat.halfSupportIntegral (breakpointPositions E j L) := by
  rw [family_perimeter_eq_semiperimeter]
  exact hL.trans_le (by simpa [breakpointPositions, EuclideanSpace.dist_eq, Real.sqrt_sq hL.le] using
    dist_le_semiperimeter_of_mem (Set.finite_range (breakpointPositions E j L)).isBounded ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩)

theorem prime_breakpoint_val_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (primeBreakpointFunctional C hℓ E p).val ((ℓ : ℚ) • T) = (primeBreakpointFunctional C hℓ E p).val T - 1 := by
  have h := breakpoint_spread_pos_of_height_pos (E := E) p.2 (Nat.cast_pos.2 hp)
  rw [primeBreakpointFunctional, dif_pos h]
  exact stabilized_padic_value_smul_prime hℓ (C.F.flat_growth_eq_perimeter _).le h (prime_gap_nonneg_on_test_tensors C hℓ _ le_rfl h) h0

/-- The normalized prime functional values on an admissible input are eventually bounded in absolute value. -/
theorem eventually_bdd_prime_normalized_val (Z : GaussianFiltrationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : FiltrationMatrixInput BinaryIndex ρ κ) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ K, ∀ᶠ p in filtrationLimitFilter, |normalizedFiltrationVal (primeBreakpointFunctional C hℓ E p) s I p.2 p.1| ≤ K := by
  cases isEmpty_or_nonempty ρ
  · exact ⟨0, by simp [normalized_val_eq_zero_of_empty_rows]⟩
  obtain ⟨K, hK⟩ := exists_layer_coupling_prime_gap_bound C hs (1 - integralDegreeFunctional Z.F s)
  refine ⟨max |integralDegreeFunctional Z.F s - 1 - (card ρ * ∑ r, ∑ i, (abs (Real.log |↑(s.v r i)|) + 1) + 1) / Real.log ℓ|
    |integralDegreeFunctional Z.F s + 1|, ?_⟩
  filter_upwards [eventually_height_two_and_window_card,
    tendsto_limit_height_atTop.eventually_ge_atTop (card ρ * (K + Real.log ℓ)),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))] with p hp hK1 ⟨hd, hu⟩
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 (by linarith)
  have h3 := h3 {ℓ} (fun _ ↦ primeBreakpointFunctional C hℓ E p) (by simpa) fun _ h T ↦ by
    rw [mem_singleton.1 h, primeBreakpointFunctional, dif_pos]
    exacts [rfl, breakpoint_spread_pos_of_height_pos _ (by linarith)]
  simp only [sum_singleton] at h3
  have := normalized_val_mono_on_integral (ψ := fixedIndexValuation _ _) hs hp.2 p.1 (prime_breakpoint_val_le_flat_val (E := E) C hℓ p)
  have h4 := (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2 (h3.trans (add_le_add (mul_le_mul_of_nonneg_left
    (h2.normalized_counts_is_distribution h1.pos h1.ne).quadratic_load_bound (by positivity)) (div_le_one_of_le₀ hK1 (by linarith))))
  exact abs_le_max_abs_abs (by linarith) (by linarith)

/-- This packages the prime breakpoint functionals and their uniform bounds as a filtration limit family. -/
def primeFiltrationLimitFamily (Z : GaussianFiltrationModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : FiltrationLimitFamily C.F I E where
  Φ := primeBreakpointFunctional C hℓ E
  scale_eq_breakpoint_spread p _ := prime_breakpoint_scale_eq_spread C hℓ p
  local_size_eq := prime_breakpoint_exponent_eq_flat C hℓ
  le := prime_breakpoint_val_le_flat_val C hℓ
  bdd := eventually_bdd_prime_normalized_val C hℓ Z

open Classical in
/-- This is the filtration limit functional obtained from the prime defect family at a prime index. -/
def primeFiltrationLimit (Z : GaussianFiltrationModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : FiltrationFunctional BinaryIndex :=
  if h : ℓ.Prime then (primeFiltrationLimitFamily C h Z I E).q else fun _ ↦ 0

theorem prime_filtration_limit_eq_of_prime (Z : GaussianFiltrationModel C.F) :
    @primeFiltrationLimit C Z I E ℓ = @FiltrationLimitFamily.q _ _ _ (primeFiltrationLimitFamily C hℓ Z I E) := by
  delta primeFiltrationLimit
  simp [hℓ]

/-- The limiting prime functionals satisfy the adelic entropy bound relative to the Gaussian model's integral degree. -/
theorem prime_limit_has_gap_entropy_bound (Z : GaussianFiltrationModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    HasPrimeGapEntropyBound I E (integralDegreeFunctional Z.F) P (primeFiltrationLimit C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  let ψ := fun ℓ ↦ if h : Nat.Prime ℓ then primeBreakpointFunctional C h E else primeBreakpointFunctional C Nat.prime_two E
  have hJ β := (Z.link _ I E (admissible_input_with_shifts hs β)).mono_left filtration_ultrafilter_le_filter
  have hlim := tendsto_finsetSum P fun ℓ h ↦ ((hJ s.β).sub
    (show Tendsto (fun p ↦ normalizedFiltrationVal (ψ ℓ p) s I p.2 p.1) _ (𝓝 (primeFiltrationLimit C Z I E ℓ s)) by
      simpa [ψ, hP ℓ h, primeFiltrationLimit, primeFiltrationLimitFamily] using
        (primeFiltrationLimitFamily C (hP ℓ h) Z I E).tendsto_normalized_val_to_limit hs)).const_mul (Real.log ℓ)
  cases isEmpty_or_nonempty ρ
  · obtain ⟨sh, w, h1, h2⟩ := zero_transport_subgradient_empty_rows hJ
    exact ⟨sh, w, h2, h1, le_of_tendsto' hlim fun _ ↦ by
      simp [normalized_val_eq_zero_of_empty_rows, weightedLogEntropy, hε.le]⟩
  obtain ⟨K, hK⟩ := exists_layer_coupling_prime_gap_bound C hs (1 - integralDegreeFunctional Z.F s)
  obtain ⟨n, hn⟩ := ((eventually_height_two_and_window_card.and ((Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)))).mono
    fun p hp ↦ hK p.2 p.1 hp.1.2 hp.1.1 (by linarith)).choice
  obtain ⟨τ, hτ⟩ := hn.choice
  obtain ⟨π, hπ⟩ := hτ.choice
  obtain ⟨w, hw, hg, hc⟩ := exists_transport_subgradient C.F hs _ (fun _ _ _ _ _ _ ↦ le_rfl) _ hJ
    ((hπ.filter_mono filtration_ultrafilter_le_filter).mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have := le_of_tendsto_of_tendsto hlim (hc.add (tendsto_const_div_limit_height _)) (filtration_ultrafilter_le_filter
    ((hπ.and (tendsto_limit_height_atTop.eventually_ge_atTop 2)).mono fun p h ↦ h.1.2.2 P (fun ℓ ↦ ψ ℓ p) hP fun ℓ hℓ T ↦ by
      simp only [ψ, hP ℓ hℓ, dite_true]
      rw [primeBreakpointFunctional, dif_pos]
      exacts [rfl, breakpoint_spread_pos_of_height_pos _ (two_pos.trans_le h.2)]))
  exact ⟨_, w, hg, hw, this.trans (by linarith)⟩

end Shukta.TensorValuations
