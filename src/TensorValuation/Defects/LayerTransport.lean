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

open HasSpliceSupportBounds in
theorem FiltrationLimitFamily.limit_degree_disjoint_context (Φ : FiltrationLimitFamily F I E) : IsDisjointContextInvariant I E Φ.q := by
  intro ρ κ R Q _ _ _ _ _ _ s s' M N x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ N = I ∧ Disjoint K N ∧ M ⊆ K :=
    ⟨I \ N, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  refine sub_eq_zero.1 (tendsto_nhds_unique (Tendsto.sub (Φ.tendsto_normalized_val_to_limit (FiltrationValuationLaws.joinVal_input_valid
    ⟨fun i ↦ prime_local_data_add (hs.1 i) hx', hs.2⟩ hs')) (Φ.tendsto_normalized_val_to_limit
    (FiltrationValuationLaws.joinVal_input_valid hs hs'))) (Tendsto.mono_left ?_ (Ultrafilter.of_le filtrationLimitFilter)))
  open FiltrationTensorPresentations Fintype Nat in
  rcases isEmpty_or_nonempty (ρ ⊕ R) with hr | ⟨r | r⟩
  · exact tendsto_const_nhds.congr fun p ↦ by simp [normalizedFiltrationVal]
  all_goals
  have hSideCondition : ∀ j, #(K ∪ N) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (filtrationTensorPresentation s' (K ∪ N) E j).c u ≠ 0 := fun j hj ↦ by
    first
    | obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp_all⟩
    | obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr (FiltrationValuationLaws.exists_nonzero_filtration_coeff (fun h0 ↦ by simpa [h0] using hi r) hj)
  have key : ∀ {c a a' b b' m X e e' : ℝ}, 0 ≤ c → a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖c * (a - X) - c * (b - X)‖ ≤ c * (e + e') := by
    rintro c a _ b _ m X e e' hc rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hc, sub_sub_sub_cancel_right]
    gcongr
    grind
  have hB p : HasBreakpointExponents (Φ.Φ p) p.2 p.1 := fun S h ↦ have : Nonempty S := ⟨⟨_, h⟩⟩; (Φ.local_size_eq p S).trans (F.flat_growth_eq_perimeter _)
  have hI i := isSupportedFiltration_mono (h i) hK'
  obtain ⟨A, A', ha⟩ := coupled_val_add_disjoint_error (ρ := ρ) hK hs.1 hx' hI h'
  obtain ⟨B, B', hb⟩ := coupled_val_add_disjoint_error (ρ := ρ) hK hs.1
    ⟨(PartitionFiltrationRays.zero_filtration_supported_valid ∅).1, IndexedPartitionFiltration.isSupported_zeroFiltration,
      hx'.2.2.1, fun s t hs hst _ ↦ by grind [zeroFiltration_apply]⟩
    hI IndexedPartitionFiltration.isSupported_zeroFiltration
  simp only [(PartitionFiltrationRays.zero_filtration_add_identities _).1] at hb
  have hc := ((tendsto_filtration_context_error_zero A A').add (tendsto_filtration_context_error_zero B B')).const_mul
    (card (ρ ⊕ R) : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_height_pos_word_exponent_ge (#(K ∪ N) + 1)] with ⟨L, j⟩ ⟨hL, hj⟩
  have hj' := Nat.le_of_succ_le hj
  exact key (by positivity) (join_weighted_val_eq_coupled_val _ (s.mapFiltrations fun x ↦ x.add x') s' hj' (hSideCondition _ hj'))
    (join_weighted_val_eq_coupled_val _ s s' hj' (hSideCondition _ hj'))
    (ha j L _ s.β hj (cast_pos.2 hL) (hB _)) (hb j L _ s.β hj (cast_pos.2 hL) (hB _))

end Shukta.TensorValuations
namespace Shukta.TensorValuations.FiltrationTransportLimits
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem eventually_height_two_and_window_card : ∀ᶠ p in filtrationLimitFilter, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [filtrationLimitFilter, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  simp_all

theorem tendsto_limit_height_atTop : Tendsto (fun p ↦ (p.1 : ℝ)) filtrationLimitFilter atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem filtration_ultrafilter_le_filter : (filtrationLimitUltrafilter : Filter (ℕ × ℕ)) ≤ filtrationLimitFilter := Ultrafilter.of_le _

theorem tendsto_const_div_limit_height K :
    Tendsto (fun p : ℕ × ℕ ↦ K / (p.1 : ℝ)) filtrationLimitUltrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_limit_height_atTop.mono_left filtration_ultrafilter_le_filter)

omit [Fintype ρ] [Fintype κ] in
theorem admissible_input_with_shifts {s : FiltrationMatrixInput BinaryIndex ρ κ} {Q} (hs : s.IsAdmissibleInput Q) β :
    (s.withShifts β).IsAdmissibleInput Q := hs

theorem integral_selected_graded_layer {V} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T} (hT : Integral T) n τ : Integral (selectedGradedLayers c T n τ) := fun z ↦ by
  unfold selectedGradedLayers
  split_ifs
  exacts [hT.approx_tensor_pow n z, ⟨0, by simp⟩]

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

theorem filtration_label_weight_count_sum (s : FiltrationMatrixInput BinaryIndex ρ κ) j τ :
    profileWeight (Λ := fun _ ↦ κ ⊕ ρ) (filtrationLabelWeights s I E j) τ =
      ∑ i, sourceColumnCount τ i * s.β i - ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j := by
  simp [profileWeight, filtrationLabelWeights, mul_sub, mul_comm]

/-- This normalizes the layer value per tensor power after subtracting filtration entropy and the height-dependent baseline. -/
def normalizedLayerVal (φ : FixedIndexTensorValuation (BreakpointCoordinate E)) (s : FiltrationMatrixInput BinaryIndex ρ κ) I j L n
    τ :=
  (φ.val (filtrationTensorLayer s I E j n τ) - ∑ i, sourceColumnCount τ i * integratedWordEntropy (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + filteredLattice I j)

/-- The normalized layer value plus its affine shift contribution is bounded by the normalized value of the shifted input. -/
theorem layer_affine_val_le_normalized_val φ (s : FiltrationMatrixInput BinaryIndex ρ κ) {j n} L
    {τ} (hn : 0 < n) (h : filtrationTensorLayer s I E j n τ ≠ 0) :
    Fintype.card ρ * (normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i) ≤
      normalizedFiltrationVal φ s I j L := by
  have key := φ.graded_val_add_weight_le_mul_sup _ (filtrationLabelWeights s I E j) _ n τ h
  rw [filtration_label_weight_count_sum] at key
  unfold normalizedFiltrationVal normalizedLayerVal
  rw [filtration_weights_eq_label_weights]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by simp_all)]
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
  refine ⟨n, τ, ⟨hn, hSideCondition, ?_⟩, ?_⟩
  · unfold normalizedFiltrationVal normalizedLayerVal
    rw [filtration_weights_eq_label_weights]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by simp_all)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) (by bound)).trans (hl n le_rfl)]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) (by bound)).trans (hl n le_rfl)]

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
    joint_count_eq_zero_iff.2 fun k ha hc ↦ ho.ne k (by simp_all),
    fun a ↦ (sum_joint_count_over_columns r i a).trans (congrFun ho.row a),
    fun c ↦ (sum_joint_count_over_rows r i c).trans (congrFun ho.localFiltrationBoxDefect c)⟩

/-- This divides the joint count array by the word length to form empirical real weights. -/
def normalizeJointCounts (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i ↦ π r i / n

variable {s : FiltrationMatrixInput BinaryIndex ρ κ} {j n : ℕ} {τ : BreakpointCoordinate E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

theorem IsSupportedCountCoupling.normalized_counts_is_distribution (h : IsSupportedCountCoupling s.v τ π) (hn : 0 < n)
    (h0 : filtrationTensorLayer s I E j n τ ≠ 0) : IsSupportedMatrixDistribution s.v (normalizeJointCounts π n) where
  nonneg r i := by unfold normalizeJointCounts
                   positivity
  supp r i h' := by simp [normalizeJointCounts, h.supp _ _ h']
  total := by
    classical
    simp only [normalizeJointCounts, h.row, ← sum_div, ← Nat.cast_sum, (layer_endpoint_counts_sum_eq h0).2]
    field_simp


theorem IsNearMaximalLayer.normalized_layer_val_lower [Nonempty ρ] {φ : FixedIndexTensorValuation (BreakpointCoordinate E)} {j n L K τ}
    (h : IsNearMaximalLayer φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ normalizedFiltrationVal φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ normalizedLayerVal φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_coupling_of_nonzero_layer h.ne
  have hβ := (hπ.normalized_counts_is_distribution h.pos h.ne).weighted_column_sum_le_sum_abs s.β
  simp [normalizeJointCounts, ← sum_div, ← Nat.cast_sum, hπ.col] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ normalizedLayerVal φ s I j L n τ + ∑ i, sourceColumnCount τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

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
  obtain ⟨K, hK⟩ := filtration_layer_val_le_entropy hs
  have hs0 : Tendsto (fun p ↦ normalizedFiltrationVal (Φ p) s I p.2 p.1) filtrationLimitUltrafilter (𝓝 (J s)) := by bound
  refine (exists_transport_limit_of_entropy_gap (π := fun p ↦ normalizeJointCounts (π p) (n p))
    (K := K + |1 - J s| + ∑ i, |s.β i| + 1) filtrationLimitUltrafilter (tendsto_limit_height_atTop.mono_left filtration_ultrafilter_le_filter) ?_).elim
    fun w ⟨hw, hcol, hA⟩ ↦ ⟨w, hw, fun β ↦ ?_, hA⟩
  · filter_upwards [h, filtration_ultrafilter_le_filter (eventually_height_two_and_window_card (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hPrimeIdealWitness
    have h1 := ht.normalized_layer_val_lower (K := 1 - J s) (by linarith) (by linarith)
    refine ⟨hπ.normalized_counts_is_distribution ht.pos ht.ne, le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 ht.pos)⟩
    rw [normalizedLayerVal, le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.2 ht.pos)] at h1
    simp only [rowMarginalEntropy, normalizeJointCounts, ← sum_div, ← Nat.cast_sum, hπ.row]
    linarith [hK F p.2 (n p) p.1 (τ p) hj (by linarith) ht.pos ht.ne, hΦ p _ (integral_selected_graded_layer _ (integral_filtration_encoded_input s p.2) _ _) ht.ne]
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ ↦ (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_const_div_limit_height (card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (shift_scale_tendsto_atTop β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp [normalizeJointCounts, ← sum_div, ← Nat.cast_sum, hπ.col, mul_sub, mul_assoc, ← mul_sum]
  linarith [show _ * (normalizedLayerVal (Φ p) s I p.2 p.1 (n p) (τ p) + ∑ i, _ / _ * β i) ≤ _ from
    layer_affine_val_le_normalized_val (Φ p) (s.withShifts β) p.1 ht.pos ht.ne, ht.top, mul_one_div (card ρ : ℝ) p.1]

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
  have hn := ht.pos
  have hD := ht.normalized_layer_val_lower (by linarith) h0
  rw [normalizedLayerVal, fixed_index_valuation_val, le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.2 hn)] at hD
  obtain ⟨π, h1, h2, h3, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  refine ⟨n, τ, π, ht, ⟨h1, h2, h3⟩, fun P ψ hP hψ ↦ ?_⟩
  simp only [rowMarginalEntropy, weightedLogEntropy, normalizeJointCounts, ← sum_div, ← Nat.cast_sum, h2]
  refine le_trans ?_ ((add_le_add_right (mul_le_mul_of_nonneg_left (hd P hP) (by positivity : (0 : ℝ) ≤ card ρ / n))
    (card ρ / L * ∑ ℓ ∈ P, Real.log ℓ)).trans ?_)
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ℓ hℓ ↦ (mul_le_mul_of_nonneg_left (sub_le_sub ht.top
      (layer_affine_val_le_normalized_val (ψ ℓ) s L ht.pos ht.ne)) (Real.log_natCast_nonneg ℓ)).trans_eq ?_
    simp [normalizedLayerVal, hψ ℓ hℓ]
    ring
  grw [log_node_abs_le_sq]
  exact le_of_eq (by field_simp; ring)

end Shukta.TensorValuations.FiltrationTransportLimits
end
end
end
