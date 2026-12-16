module

public import TensorValuation.Defects.AdelicPrimeBounds
public import TensorValuation.Gaussian.OrderedMatrixValues
public import TensorValuation.Gaussian.DirectionalLaws
import TensorValuation.Defects.EquivariantLabels

/-! Uses near-maximal tensor-power layers to construct supported transport subgradients and bound centered prime gaps by conditional entropy. -/

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

section context
open FiltrationTensorPresentations
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem joinVal_input_valid {Q} {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) : (s.joinVal s').IsAdmissibleInput Q :=
  FiltrationValuationLaws.joinVal_input_valid hs hs'

open HasSpliceSupportBounds in
private theorem zero_filtration_prime_local_data (hE : ∀ a ∈ E, 0 < a) : PrimeLocalData I E IndexedPartitionFiltration.inducedConstruction :=
  ⟨⟨⟨∅, isSupported_zeroFiltration⟩, fun t ht ↦ by simp [zeroFiltration_apply, ht]⟩,
    isSupportedFiltration_mono isSupported_zeroFiltration (empty_subset I), hE,
    fun s t hs hst _ ↦ by simp [zeroFiltration_apply, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem add_zero_partition_filtration (x : IndexedPartitionFiltration BinaryIndex) : x.add IndexedPartitionFiltration.inducedConstruction = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [IndexedPartitionFiltration.add, HasSpliceSupportBounds.zeroFiltration_apply, ht]

private theorem FiltrationLimitFamily.limit_family_has_breakpoint_exponents (Φ : FiltrationLimitFamily F I E) p : HasBreakpointExponents (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.local_size_eq p S).trans (F.flat_growth_eq_perimeter _)

open Fintype Nat in
/-- The normalized joined value difference for two admissible disjoint contexts tends to zero. -/
private theorem FiltrationLimitFamily.tendsto_context_value_difference_zero {I₁ I₂ : Finset BinaryIndex} (hd : Disjoint I₁ I₂)
    (Φ : FiltrationLimitFamily F (I₁ ∪ I₂) E) {s : FiltrationMatrixInput BinaryIndex ρ κ} {s' : FiltrationMatrixInput BinaryIndex ρ' κ'}
    (hs : s.IsAdmissibleInput (PrimeLocalData (I₁ ∪ I₂) E)) (hs' : s'.IsAdmissibleInput (PrimeLocalData (I₁ ∪ I₂) E))
    (h : s.IsFinitelySupportedSubspace I₁) {x' x''} (hx' : PrimeLocalData (I₁ ∪ I₂) E x') (h' : x'.IsSupportedFiltration I₂)
    (hx'' : PrimeLocalData (I₁ ∪ I₂) E x'') (h'' : x''.IsSupportedFiltration I₂) :
    Tendsto (fun p : ℕ × ℕ ↦
      normalizedFiltrationVal (Φ.Φ p) ((s.mapFiltrations fun x ↦ x.add x').joinVal s') (I₁ ∪ I₂) p.2 p.1 -
      normalizedFiltrationVal (Φ.Φ p) ((s.mapFiltrations fun x ↦ x.add x'').joinVal s') (I₁ ∪ I₂) p.2 p.1)
      filtrationLimitFilter (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p ↦ by simp [normalizedFiltrationVal]
  have hSideCondition : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (filtrationTensorPresentation s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (BalancedWindowWord.nonempty_of_construction hj).some), by simp [filtrationTensorPresentation, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(card (ρ ⊕ ρ') : ℝ) * (a - X) - card (ρ ⊕ ρ') * (b - X)‖ ≤
        card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := coupled_val_add_disjoint_error (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := coupled_val_add_disjoint_error (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((tendsto_filtration_context_error_zero K₁ K₁').add (tendsto_filtration_context_error_zero K₂ K₂')).const_mul
    (card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_height_pos_word_exponent_ge (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (join_weighted_val_eq_coupled_val _ (s.mapFiltrations fun x ↦ x.add x') s' hj' (hSideCondition _ hj'))
    (join_weighted_val_eq_coupled_val _ (s.mapFiltrations fun x ↦ x.add x'') s' hj' (hSideCondition _ hj'))
    (h₁ p.2 p.1 _ s.β hj (cast_pos.2 hL) (Φ.limit_family_has_breakpoint_exponents p))
    (h₂ p.2 p.1 _ s.β hj (cast_pos.2 hL) (Φ.limit_family_has_breakpoint_exponents p))

end context

open HasSpliceSupportBounds in
theorem FiltrationLimitFamily.limit_degree_disjoint_context (Φ : FiltrationLimitFamily F I E) : IsDisjointContextInvariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.mapFiltrations (fun x ↦ x.add IndexedPartitionFiltration.inducedConstruction) = s := by
    cases s
    simp [FiltrationMatrixInput.mapFiltrations, add_zero_partition_filtration]
  have statusFlagWeight : (s.mapFiltrations fun x ↦ x.add x').IsAdmissibleInput (PrimeLocalData (K ∪ I₂) E) :=
    ⟨fun i ↦ prime_local_data_add (hs.1 i) hx', hs.2⟩
  have t := Φ.tendsto_context_value_difference_zero hK hs hs' (fun i ↦ isSupportedFiltration_mono (h i) hK') hx' h'
    (zero_filtration_prime_local_data hx'.2.2.1) (isSupportedFiltration_mono isSupported_zeroFiltration (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_normalized_val_to_limit (joinVal_input_valid statusFlagWeight hs')).sub
    (Φ.tendsto_normalized_val_to_limit (joinVal_input_valid hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end Shukta.TensorValuations
namespace Shukta.TensorValuations.FiltrationTransportLimits
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem eventually_height_two_and_window_card : ∀ᶠ p in filtrationLimitFilter, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [filtrationLimitFilter, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_limit_height_atTop : Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) filtrationLimitFilter atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem filtration_ultrafilter_le_filter : (filtrationLimitUltrafilter : Filter (ℕ × ℕ)) ≤ filtrationLimitFilter := Ultrafilter.of_le _

theorem tendsto_const_div_limit_height K :
    Tendsto (fun p : ℕ × ℕ ↦ K / (p.1 : ℝ)) filtrationLimitUltrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_limit_height_atTop.mono_left filtration_ultrafilter_le_filter)

omit [Fintype ρ] [Fintype κ] in
theorem admissible_input_with_shifts {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q} (hs : s.IsAdmissibleInput Q) β :
    (s.withShifts β).IsAdmissibleInput Q := hs

theorem integral_selected_graded_layer {V} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) n
    (τ : ∀ v, Λ v → ℕ) : Integral (selectedGradedLayers c T n τ) := fun z ↦ by
  choose f hf using fun i ↦ hT fun v ↦ z v i
  unfold selectedGradedLayers; split_ifs
  exacts [⟨∏ i, f i, by simp [approx_tensor_pow, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem normalized_val_eq_zero_of_empty_rows [IsEmpty ρ] (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) j
    (L : ℝ) : normalizedFiltrationVal φ s I j L = 0 := by
  simp [normalizedFiltrationVal]

theorem normalized_val_mono_on_integral {φ ψ : FixedIndexTensorValuation (BreakpointCoordinate E)} {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q : IndexedPartitionFiltration BinaryIndex → Prop}
    (hs : s.IsAdmissibleInput Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : normalizedFiltrationVal φ s I j L ≤ normalizedFiltrationVal ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [normalizedFiltrationVal]
  unfold normalizedFiltrationVal
  gcongr
  exact φ.weighted_val_mono_of_slice_comparison ψ (encoded_input_ne_zero_of_admissible hs hj) _ fun n τ hp ↦
    h _ (integral_selected_graded_layer _ (integral_filtration_encoded_input s j) n τ) hp

omit [DecidableEq ρ] in
theorem filtration_label_weight_count_sum (s : FiltrationMatrixInput BinaryIndex ρ κ) (j : ℕ) (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) :
    profileWeight (Λ := fun _ ↦ κ ⊕ ρ) (filtrationLabelWeights s I E j) τ =
      ∑ i, sourceColumnCount τ i * s.β i - ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j := by
  simp [profileWeight, filtrationLabelWeights, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

/-- This normalizes the layer value per tensor power after subtracting filtration entropy and the height-dependent baseline. -/
def normalizedLayerVal (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) L n
    τ :=
  (φ.val (filtrationTensorLayer s I E j n τ) - ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + filteredLattice I j)

/-- The normalized layer value plus its affine shift contribution is bounded by the normalized value of the shifted input. -/
theorem layer_affine_val_le_normalized_val φ (s : FiltrationMatrixInput BinaryIndex ρ κ) {j n : ℕ} L
    {τ} (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * β i) ≤
      normalizedFiltrationVal φ (s.withShifts β) I j L := by
  replace h : filtrationTensorLayer (s.withShifts β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (normalizedLayerVal φ (s.withShifts β) I j L n τ +
    ∑ i, (sourceColumnCount τ i : ℝ) / n * (s.withShifts β).β i) ≤ _
  generalize s.withShifts β = t at h ⊢
  have key := φ.graded_val_add_weight_le_mul_sup _ (filtrationLabelWeights t I E j) _ n τ h
  rw [filtration_label_weight_count_sum] at key
  unfold normalizedFiltrationVal normalizedLayerVal
  rw [filtration_weights_eq_label_weights]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

/-- A positive-power nonzero layer reaches the normalized filtration value up to the stated inverse-height error. -/
structure IsNearMaximalLayer (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : filtrationTensorLayer s I E j n τ ≠ 0
  top : normalizedFiltrationVal φ s I j L ≤
    Fintype.card ρ * (normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i + 1 / L)

open Real in
/-- A sufficiently large tensor power admits a near-maximal nonzero layer and makes the logarithmic count overhead small per power. -/
theorem exists_near_maximal_large_layer [Nonempty ρ] (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) {s : FiltrationMatrixInput BinaryIndex ρ κ}
    {Q : IndexedPartitionFiltration BinaryIndex → Prop} (hs : s.IsAdmissibleInput Q) {j} (hj : #I ≤ j) {L} (hL : 0 < L) C :
    ∃ n τ, IsNearMaximalLayer φ s I j L n τ ∧ C * log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := TensorPowerApproximations.exists_log_cost_lt_linear_budget
    (max C (φ.G * ∑ _v : BreakpointCoordinate E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, hSideCondition, ht⟩ := φ.exists_common_top_time (fun _ a ↦ a.1) (filtrationLabelWeights s I E j) (encoded_input_ne_zero_of_admissible hs hj) n
  rw [filtration_label_weight_count_sum] at ht
  have hPositiveLimitOrScale : 0 ≤ log (n + 1) := log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, hSideCondition, ?_⟩, ?_⟩
  · unfold normalizedFiltrationVal normalizedLayerVal
    rw [filtration_weights_eq_label_weights]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) hPositiveLimitOrScale).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) hPositiveLimitOrScale).trans hm]

/-- The count array is supported on nonzero matrix entries and has the row and column marginals of the grade profile. -/
structure IsSupportedCountCoupling (v : Matrix ρ κ ℤ) (τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = matrixRowSupportCount τ r
  col : ∀ i, ∑ r, π r i = sourceColumnCount τ i

open FiltrationTensorCounts in
theorem exists_coupling_of_nonzero_layer {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ}
    (h : filtrationTensorLayer s I E j n τ ≠ 0) : ∃ π, IsSupportedCountCoupling s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := exists_supported_word_of_layer_ne_zero h
  exact ⟨indexedPairingMatrix r i, fun a c h0 ↦
    joint_count_eq_zero_iff.2 fun k ha hc ↦ ho.ne k (by rw [ha, hc, h0]),
    fun a ↦ (sum_joint_count_over_columns r i a).trans (congrFun ho.row a),
    fun c ↦ (sum_joint_count_over_rows r i c).trans (congrFun ho.localFiltrationBoxDefect c)⟩

/-- This divides the joint count array by the word length to form empirical real weights. -/
def normalizeJointCounts (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i ↦ π r i / n

section normalizeJointCounts
variable {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem IsSupportedCountCoupling.sum_normalized_counts_row (h : IsSupportedCountCoupling s.v τ π) (r : ρ) :
    ∑ i, normalizeJointCounts π n r i = matrixRowSupportCount τ r / n := by
  simp only [normalizeJointCounts, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem IsSupportedCountCoupling.sum_normalized_counts_col (h : IsSupportedCountCoupling s.v τ π) (i : κ) :
    ∑ r, normalizeJointCounts π n r i = sourceColumnCount τ i / n := by
  simp only [normalizeJointCounts, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem IsSupportedCountCoupling.row_entropy_normalized_counts (h : IsSupportedCountCoupling s.v τ π) :
    rowMarginalEntropy (normalizeJointCounts π n) = ∑ r, Real.negMulLog (matrixRowSupportCount τ r / n) := by
  simp only [rowMarginalEntropy, h.sum_normalized_counts_row]

theorem IsSupportedCountCoupling.normalized_counts_is_distribution (h : IsSupportedCountCoupling s.v τ π) (hn : 0 < n)
    (h0 : filtrationTensorLayer s I E j n τ ≠ 0) : IsSupportedMatrixDistribution s.v (normalizeJointCounts π n) where
  nonneg r i := by unfold normalizeJointCounts; positivity
  supp r i statusFlagWeight := by simp [normalizeJointCounts, h.supp r i statusFlagWeight]
  total := by
    classical
    simp only [h.sum_normalized_counts_row, ← sum_div, ← Nat.cast_sum, (layer_endpoint_counts_sum_eq h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end normalizeJointCounts

end Shukta.TensorValuations.FiltrationTransportLimits
namespace Shukta.TensorValuations.FiltrationTransportLimits
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}
  {s : FiltrationMatrixInput BinaryIndex ρ κ}

theorem IsNearMaximalLayer.normalized_layer_val_lower [Nonempty ρ] {φ : FixedIndexTensorValuation (BreakpointCoordinate E)} {j n : ℕ} {L K : ℝ}
    {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ}
    (h : IsNearMaximalLayer φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ normalizedFiltrationVal φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ normalizedLayerVal φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_coupling_of_nonzero_layer h.ne
  have hβ := (hπ.normalized_counts_is_distribution h.pos h.ne).weighted_column_sum_le_sum_abs s.β
  simp only [hπ.sum_normalized_counts_col] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

/-- The normalized flat layer value is bounded above by a constant minus the height times the row entropy deficit. -/
theorem normalized_layer_val_le_entropy_gap (hs : s.IsAdmissibleInput (PrimeLocalData I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → filtrationTensorLayer s I E j n τ ≠ 0 → IsSupportedCountCoupling s.v τ π →
    normalizedLayerVal (fixedIndexValuation F.toTensorValuation (breakpointPositions E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - rowMarginalEntropy (normalizeJointCounts π n)) := by
  classical
  obtain ⟨K, hK⟩ := filtration_layer_val_le_entropy hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ ↦ ?_⟩
  rw [normalizedLayerVal, fixed_index_valuation_val, hπ.row_entropy_normalized_counts, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

open Fintype in
/-- A limit of near-maximal layers provides a supported transport weight whose column masses form a subgradient. -/
theorem exists_transport_subgradient [Nonempty ρ] (F : Flat) (hs : s.IsAdmissibleInput (PrimeLocalData I E))
    (Φ : ℕ × ℕ → FixedIndexTensorValuation (BreakpointCoordinate E))
    (hΦ : ∀ p {X : BreakpointCoordinate E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (placeTensor T (breakpointPositions E p.2 p.1)))
    (J : FiltrationFunctional BinaryIndex)
    (shift_scale_tendsto_atTop : ∀ β, Tendsto (fun p ↦ normalizedFiltrationVal (Φ p) (s.withShifts β) I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → BreakpointCoordinate E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in filtrationLimitUltrafilter, IsNearMaximalLayer (Φ p) s I p.2 p.1 (n p) (τ p) ∧ IsSupportedCountCoupling s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsTransportWeight s.v (fun i ↦ ∑ r, w r i) w ∧ IsSubgradientAt J s (fun i ↦ ∑ r, w r i) ∧
      Tendsto (fun p ↦ card ρ * (weightedLogEntropy s.v (normalizeJointCounts (π p) (n p)) -
        rowMarginalEntropy (normalizeJointCounts (π p) (n p)))) filtrationLimitUltrafilter
        (𝓝 (weightedLogEntropy s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := normalized_layer_val_le_entropy_gap hs
  have hs0 : Tendsto (fun p ↦ normalizedFiltrationVal (Φ p) s I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J s)) := shift_scale_tendsto_atTop s.β
  have hEventuallyLocal : ∀ᶠ p in filtrationLimitUltrafilter, IsSupportedMatrixDistribution s.v (normalizeJointCounts (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (card ρ) - rowMarginalEntropy (normalizeJointCounts (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, filtration_ultrafilter_le_filter (eventually_height_two_and_window_card (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hPrimeIdealWitness
    have h1 := ht.normalized_layer_val_lower (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.normalized_counts_is_distribution ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold normalizedLayerVal; gcongr; exact hΦ p _ (integral_selected_graded_layer _ (integral_filtration_encoded_input s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, hAdelicStarBound⟩ := exists_transport_limit_of_entropy_gap filtrationLimitUltrafilter (tendsto_limit_height_atTop.mono_left filtration_ultrafilter_le_filter) hEventuallyLocal
  refine ⟨w, hw, fun β ↦ ?_, hAdelicStarBound⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ ↦ (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_const_div_limit_height (card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (shift_scale_tendsto_atTop β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.sum_normalized_counts_col, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [layer_affine_val_le_normalized_val (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (card ρ : ℝ) p.1]

open Fintype in
/-- Near-maximal layers admit supported count couplings that control the centered prime gaps by conditional weighted entropy and inverse-height error. -/
theorem exists_layer_coupling_prime_gap_bound [Nonempty ρ] (C : MinimalFlatValuationData) (hs : s.IsAdmissibleInput (PrimeLocalData I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ normalizedFiltrationVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L →
      ∃ n τ π, IsNearMaximalLayer (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L n τ ∧ IsSupportedCountCoupling s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → FixedIndexTensorValuation (BreakpointCoordinate E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (BreakpointCoordinate E → Fin n → FiltrationTensorLabel ρ κ I j) → ℚ,
            (ψ ℓ).val T = stabilizedPadicTensorValue C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (breakpointPositions E j L)) T (breakpointPositions E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (normalizedFiltrationVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L -
            normalizedFiltrationVal (ψ ℓ) s I j L) ≤
            card ρ * (weightedLogEntropy s.v (normalizeJointCounts π n) - rowMarginalEntropy (normalizeJointCounts π n)) +
              card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := exists_layer_prime_defect_bound C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 ↦ ?_⟩
  obtain ⟨n, τ, ht, log_node_abs_le_sq⟩ := exists_near_maximal_large_layer (L := L) (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.normalized_layer_val_lower (by linarith) h0
  rw [normalizedLayerVal, fixed_index_valuation_val, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, hCoordinateFormula, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : IsSupportedCountCoupling s.v τ π := ⟨hsupp, hCoordinateFormula, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ ↦ ?_⟩
  specialize hd P hP
  rw [← hπ.row_entropy_normalized_counts] at hd
  change _ ≤ n * (weightedLogEntropy s.v (normalizeJointCounts π n) - rowMarginalEntropy (normalizeJointCounts π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (normalizedFiltrationVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L -
      normalizedFiltrationVal (ψ ℓ) s I j L) ≤
      card ρ / n * (Real.log ℓ * (C.F.val (placeTensor (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L)) -
        stabilizedPadicTensorValue C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (breakpointPositions E j L)) (filtrationTensorLayer s I E j n τ) (breakpointPositions E j L))) +
        card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ normalizedFiltrationVal (ψ ℓ) s I j L := layer_affine_val_le_normalized_val (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (card ρ *
          (normalizedLayerVal (fixedIndexValuation C.F.toTensorValuation (breakpointPositions E j L)) s I j L n τ -
          normalizedLayerVal (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [normalizedLayerVal, fixed_index_valuation_val, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ card ρ / n * (n * (weightedLogEntropy s.v (normalizeJointCounts π n) - rowMarginalEntropy (normalizeJointCounts π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end Shukta.TensorValuations.FiltrationTransportLimits
end
end
end
