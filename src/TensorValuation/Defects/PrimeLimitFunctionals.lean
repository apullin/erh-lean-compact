module

public import TensorValuation.Defects.AdelicPrimeBounds
import TensorValuation.Defects.LayerTransport

/-! Constructs prime breakpoint limit functionals and transfers conditional entropy estimates to their adelic gaps. -/

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
open FiltrationTransportLimits
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem limit_eq_zero_of_empty_row_values {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E)} {s : FiltrationMatrixInput BinaryIndex ρ κ} {a}
    (h : Tendsto (fun p ↦ normalizedFiltrationVal (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [normalized_val_eq_zero_of_empty_rows]; exact tendsto_const_nhds)

private theorem zero_transport_subgradient_empty_rows {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {J : FiltrationFunctional BinaryIndex} (shift_scale_tendsto_atTop : ∀ β, J (s.withShifts β) = J s) : IsTransportWeight s.v 0 0 ∧ IsSubgradientAt J s 0 :=
  ⟨⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, isEmptyElim, fun _ ↦ by simp⟩, fun β ↦ by simp [shift_scale_tendsto_atTop]⟩

private theorem FiltrationLimitFamily.exists_admissible_weight_entropy_sup (Φ : FiltrationLimitFamily F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ sh w, IsTransportWeight s.v sh w ∧ IsSubgradientAt Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, zero_transport_subgradient_empty_rows fun β ↦
      (limit_eq_zero_of_empty_row_values (Φ.tendsto_normalized_val_to_limit (admissible_input_with_shifts hs β))).trans (limit_eq_zero_of_empty_row_values (Φ.tendsto_normalized_val_to_limit hs)).symm⟩
  have h : ∀ᶠ p in filtrationLimitFilter, ∃ x : ℕ × _ × _,
      IsNearMaximalLayer (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ IsSupportedCountCoupling s.v x.2.1 x.2.2 :=
    (eventually_height_two_and_window_card (I := I)).mono fun p hp ↦ by
      obtain ⟨n, τ, h1, -⟩ := exists_near_maximal_large_layer (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := exists_coupling_of_nonzero_layer h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, hSubgradBound, -⟩ := exists_transport_subgradient (π := fun p ↦ (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β ↦ Φ.tendsto_normalized_val_to_limit (admissible_input_with_shifts hs β))
    (hf.filter_mono filtration_ultrafilter_le_filter)
  exact ⟨_, w, hw, hSubgradBound⟩

open FiltrationMatrixInput in
private theorem joinVal_input_valid {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q} {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (hs : s.IsAdmissibleInput Q)
    (hs' : s'.IsAdmissibleInput Q) : (s.joinVal s').IsAdmissibleInput Q := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · cases i <;> simp [joinVal, initialIndicatorProfile, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' ↦ by cases j' <;> simp [joinVal, initialIndicatorProfile, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' ↦ by cases j' <;> simp [joinVal, initialIndicatorProfile, hi]⟩

open FiltrationMatrixInput Fintype in
private theorem transport_left_column_mass_sum {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} {sh w} (h : IsTransportWeight (s.joinVal s').v sh w) :
    ∑ i, sh (.inl i) = card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i ↦ h.supp _ _ (by simp [joinVal, initialIndicatorProfile])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i ↦ h.supp _ _ (by simp [joinVal, initialIndicatorProfile])
  simp_rw [← h.col, sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j ↦ h.row (.inl j)
  simp only [sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

open Fintype in
private theorem FiltrationLimitFamily.limit_degree_shift_lower (Φ : FiltrationLimitFamily F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {s' : FiltrationMatrixInput BinaryIndex ρ' κ'} (c : ℝ) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData I E)) :
    Φ.q (s.joinVal s') + card ρ * c ≤ Φ.q ((s.withShifts fun i ↦ s.β i + c).joinVal s') := by
  obtain ⟨sh, w, hw, hSubgradBound⟩ := Φ.exists_admissible_weight_entropy_sup (joinVal_input_valid hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i ↦ s.β i + c) s'.β i - (s.joinVal s').β i) =
      card ρ * c := by
    rw [sum_sum_type, ← transport_left_column_mass_sum hw, sum_mul]
    simp [FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile]
  rw [← h]
  exact hSubgradBound _

theorem FiltrationLimitFamily.limit_degree_block_shift (Φ : FiltrationLimitFamily F I E) : HasBlockShiftDegreeLaw I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.limit_degree_shift_lower (s := ⟨v, x, fun i ↦ β i + c⟩) (-c) hs hs'
  have := Φ.limit_degree_shift_lower c hs hs'
  simp only [FiltrationMatrixInput.withShifts, add_neg_cancel_right] at h this ⊢
  linarith

theorem FiltrationLimitFamily.bump_filtration_le_scaled_partition (Φ : FiltrationLimitFamily F I E) (Z : GaussianFiltrationModel F) : IsDegreeBoundedBy I E Φ.q (integralDegreeFunctional Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendsto_normalized_val_to_limit hs) ((Z.link s I E hs).mono_left filtration_ultrafilter_le_filter)
    (((eventually_height_two_and_window_card (I := I)).filter_mono filtration_ultrafilter_le_filter).mono fun p hp ↦
      normalized_val_mono_on_integral hs hp.2 _ (Φ.le p))

variable (C : MinimalFlatValuationData) {ℓ : ℕ} (hℓ : ℓ.Prime)

/-- This is the prime defect functional at the breakpoint positions, using the ordinary flat functional at zero spread. -/
def primeBreakpointFunctional E (p : ℕ × ℕ) :=
  if h : 0 < Flat.halfSupportIntegral (breakpointPositions E p.2 p.1) then C.primeDefectFunctional hℓ _ h
  else fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1)

theorem prime_breakpoint_scale_eq_spread (p : ℕ × ℕ) : (primeBreakpointFunctional C hℓ E p).G = Flat.halfSupportIntegral (breakpointPositions E p.2 p.1) := by
  unfold primeBreakpointFunctional
  split_ifs
  · rfl
  · exact C.F.flat_growth_eq_perimeter _

theorem prime_breakpoint_exponent_eq_flat p (S : Finset (BreakpointCoordinate E)) :
    (primeBreakpointFunctional C hℓ E p).g S = C.F.g fun v : S ↦ breakpointPositions E p.2 p.1 v := by
  unfold primeBreakpointFunctional
  split_ifs <;> rfl

theorem prime_breakpoint_val_le_flat_val (p : ℕ × ℕ) {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (primeBreakpointFunctional C hℓ E p).val T ≤ C.F.val (placeTensor T (breakpointPositions E p.2 p.1)) := by
  unfold primeBreakpointFunctional
  split_ifs with h
  · exact stabilized_padic_value_le_integral_val hℓ (C.F.flat_growth_eq_perimeter _).le h (prime_gap_nonneg_on_test_tensors C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem breakpoint_spread_pos_of_height_pos (F : Flat) j {L} (hL : 0 < L) :
    0 < Flat.halfSupportIntegral (breakpointPositions E j L) := by
  rw [← F.flat_growth_eq_perimeter]
  refine lt_of_lt_of_le ?_
    (F.g_le_of_range_subset (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.toTensorValuation.d _ _
    rw [F.d_eq_euclidean_dist]
    simp [EuclideanSpace.dist_eq, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [breakpointPositions]⟩, ⟨.inl true, by simp [breakpointPositions]⟩]

theorem prime_breakpoint_val_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (primeBreakpointFunctional C hℓ E p).val ((ℓ : ℚ) • T) = (primeBreakpointFunctional C hℓ E p).val T - 1 := by
  have h := breakpoint_spread_pos_of_height_pos (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [primeBreakpointFunctional, dif_pos h]
  exact stabilized_padic_value_smul_prime hℓ (C.F.flat_growth_eq_perimeter _).le h (prime_gap_nonneg_on_test_tensors C hℓ _ le_rfl h) h0

/-- Eventually, a near-maximal layer and supported coupling give a common conditional entropy bound for the prime gaps. -/
private theorem eventually_layer_prime_gap_bound (Z : GaussianFiltrationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : FiltrationMatrixInput BinaryIndex ρ κ} (hs : s.IsAdmissibleInput (PrimeLocalData I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = primeBreakpointFunctional C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in filtrationLimitFilter, ∃ x : ℕ × _ × _,
      (IsNearMaximalLayer (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        IsSupportedCountCoupling s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (normalizedFiltrationVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1)) s I p.2 p.1 -
          normalizedFiltrationVal (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (weightedLogEntropy s.v (normalizeJointCounts x.2.2 x.1) - rowMarginalEntropy (normalizeJointCounts x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := exists_layer_coupling_prime_gap_bound C hs (1 - integralDegreeFunctional Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_height_two_and_window_card (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ ↦ ψ ℓ p) hP fun ℓ hℓ T ↦ ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, primeBreakpointFunctional, dif_pos (breakpoint_spread_pos_of_height_pos C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

/-- The normalized prime functional values on an admissible input are eventually bounded in absolute value. -/
theorem eventually_bdd_prime_normalized_val (Z : GaussianFiltrationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : FiltrationMatrixInput BinaryIndex ρ κ) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ K : ℝ, ∀ᶠ p in filtrationLimitFilter, |normalizedFiltrationVal (primeBreakpointFunctional C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p ↦ by simp [normalized_val_eq_zero_of_empty_rows]⟩
  obtain ⟨K, hK⟩ := eventually_layer_prime_gap_bound C Z hs (P := {ℓ}) (fun _ h ↦ mem_singleton.1 h ▸ hℓ)
    (fun _ ↦ primeBreakpointFunctional C hℓ E) fun _ h ↦ by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), IsSupportedMatrixDistribution s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (weightedLogEntropy s.v π - rowMarginalEntropy π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h ↦ (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.quadratic_load_bound (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|integralDegreeFunctional Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, eventually_height_two_and_window_card (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds tendsto_limit_height_atTop).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.normalized_counts_is_distribution h1.pos h1.ne) (h3.trans (by linarith))
  have := normalized_val_mono_on_integral (φ := primeBreakpointFunctional C hℓ E p) (ψ := fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1))
    hs hp.2 p.1 (prime_breakpoint_val_le_flat_val C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (integralDegreeFunctional Z.F s)],
    by linarith [le_abs_self (integralDegreeFunctional Z.F s), abs_nonneg M]⟩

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
  beta_reduce
  let ψ := fun ℓ ↦ if h : Nat.Prime ℓ then primeBreakpointFunctional C h E else primeBreakpointFunctional C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p ↦ normalizedFiltrationVal (ψ ℓ p) s I p.2 p.1) filtrationLimitUltrafilter
      (𝓝 (primeFiltrationLimit C Z I E ℓ s)) := fun ℓ h ↦ by
    rw [prime_filtration_limit_eq_of_prime C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), primeFiltrationLimitFamily] using (primeFiltrationLimitFamily C (hP ℓ h) Z I E).tendsto_normalized_val_to_limit hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := limit_eq_zero_of_empty_row_values (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := zero_transport_subgradient_empty_rows (s := s) (J := integralDegreeFunctional Z.F) fun β ↦
      (limit_eq_zero_of_empty_row_values (Z.link _ I E (admissible_input_with_shifts hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h ↦ ?_).trans_le (by simp [weightedLogEntropy, hε.le])
    simp [limit_eq_zero_of_empty_row_values (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := eventually_layer_prime_gap_bound C Z hs hP ψ fun ℓ h ↦ dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, hSubgradBound, hc⟩ := exists_transport_subgradient (π := fun p ↦ (f p).2.2) C.F hs
    (fun p ↦ fixedIndexValuation C.F.toTensorValuation (breakpointPositions E p.2 p.1)) (fun _ _ _ _ _ _ ↦ le_rfl) (integralDegreeFunctional Z.F)
    (fun β ↦ (Z.link _ I E (admissible_input_with_shifts hs β)).mono_left filtration_ultrafilter_le_filter)
    ((hf.filter_mono filtration_ultrafilter_le_filter).mono fun _ h ↦ h.1)
  refine ⟨_, w, hSubgradBound, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h ↦
    (((Z.link s I E hs).mono_left filtration_ultrafilter_le_filter).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (tendsto_const_div_limit_height K)) ((hf.filter_mono filtration_ultrafilter_le_filter).mono fun _ h ↦ h.2)
  linarith

end Shukta.TensorValuations
