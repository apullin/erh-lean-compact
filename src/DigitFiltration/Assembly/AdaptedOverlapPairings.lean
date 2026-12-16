module

public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Profiles.LogarithmicPairings

/-! Decomposes pairs of digit assemblies by layer overlaps and computes exact pairings at distinct adapted projective points. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.DigitProfilePairing ShuktaAnalysis.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

private theorem first_digit_mul (hn : 0 < n) (x y : ZMod (p ^ n)) : zmodBaseDigit p 0 (x * y) = zmodBaseDigit p 0 x * zmodBaseDigit p 0 y := by
  have hd := dvd_pow_self p hn.ne'
  simp only [lowest_digit_eq_reduction, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem first_digit_add (hn : 0 < n) (x y : ZMod (p ^ n)) : zmodBaseDigit p 0 (x + y) = zmodBaseDigit p 0 x + zmodBaseDigit p 0 y := by
  have hd := dvd_pow_self p hn.ne'
  simp only [lowest_digit_eq_reduction, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem first_digit_sub (hn : 0 < n) (x y : ZMod (p ^ n)) : zmodBaseDigit p 0 (x - y) = zmodBaseDigit p 0 x - zmodBaseDigit p 0 y := by
  have hd := dvd_pow_self p hn.ne'
  simp only [lowest_digit_eq_reduction, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem first_digit_ne_zero_of_isUnit (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : zmodBaseDigit p 0 x ≠ 0 := by
  have hd := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := first_digit_mul hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, lowest_digit_eq_reduction, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

/-- A two-coordinate linear change with unit determinant preserves joint uniformity over the prime-power residue ring. -/
private theorem joint_uniform_of_unit_det_combo {X Y : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement X Y)) {α β γ δ}
    (hd : IsUnit (α * δ - β * γ)) :
    IsLocallyUniform (commonRefinement (fun ω ↦ α * X ω + β * Y ω) (fun ω ↦ γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine IsLocallyUniform.uniform_of_same_fibers h fun ω ω' ↦ ?_
  simp only [commonRefinement, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

/-- A two-by-two matrix with unit determinant preserves joint uniformity of its two row combinations. -/
private theorem joint_uniform_matrix_rows {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    IsLocallyUniform (commonRefinement (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', hMatrixDetNeZero⟩ := exists_unit_det_in_projective_coords g hg E₁ E₂ (0 : ZMod p)
  have h := joint_uniform_of_unit_det_combo (projective_pair_uniform_and_equivalent (p := p) hE (0 : ZMod p)).1 hMatrixDetNeZero
  rw [show windowLogLinearForm (g 0) ![E₁, E₂] = _ from funext hL, funext hL']
  exact h

private theorem graded_slice_eq_projector_image (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y)
    (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])) :
    conePairing (assemblePrimePowerDigitFiltration S n x (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ assemblePrimePowerDigitFiltration S n y (windowLogLinearForm (g 1) ![E₁, E₂])) (projectiveDigitPair S n b e E₁ E₂ w) =
      limitTowerPairing p n x e + limitTowerPairing p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', hMatrixDetNeZero⟩ := exists_unit_det_in_projective_coords g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply isUnit_of_first_digit_ne_zero
    intro h0
    apply hw
    have hα : zmodBaseDigit p 0 α ≠ 0 := by
      intro hα0
      apply first_digit_ne_zero_of_isUnit hn hMatrixDetNeZero
      rw [first_digit_sub hn, first_digit_mul hn, first_digit_mul hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω ↦ ?_⟩
    rw [hL ω, first_digit_add hn, first_digit_mul hn, first_digit_mul hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := projectiveLinearDigit E₁ E₂ w with hX
  set Y := projectiveComplementDigit E₁ E₂ w with hY
  have hXY := (projective_pair_uniform_and_equivalent hE w).1
  obtain ⟨Δ, hΔ⟩ := hMatrixDetNeZero
  rw [show windowLogLinearForm (g 0) ![E₁, E₂] = _ from funext hL, funext hL']
  set Λ : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ α * X ω + β * Y ω with hΛ
  set Λ' : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ γ * X ω + δ * Y ω with hLambdaComparison
  have hCostLeMulLambda : IsLocallyUniform (commonRefinement X Λ) := by
    have h := joint_uniform_of_unit_det_combo hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω ↦ (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have hPivotPairUniform : IsLocallyUniform (commonRefinement Λ' Λ) := by
    refine joint_uniform_of_unit_det_combo hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have hFirstEliminatedCoordinateEq : (fun ω ↦ (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have hDeterminantInvMul : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * hDeterminantInvMul
  have s1 := assemble_box_eq_of_unit_shear S hy hx 0 (fun m μ hμ ↦ by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) hPivotPairUniform
  rw [hFirstEliminatedCoordinateEq] at s1
  have hSecondPivotCoordinateEq : (fun ω ↦ (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := assemble_box_eq_of_unit_shear S he hb 0 (fun m μ hμ ↦ by simpa using hSecondProfileDominated m μ hμ) hβ.unit α hXY.swap
  rw [hSecondPivotCoordinateEq] at s2
  have hWeightedIntegrandEstimate : projectiveDigitPair S n b e E₁ E₂ w = assemblePrimePowerDigitFiltration S n e Λ ⊞₂ assemblePrimePowerDigitFiltration S n b X := by
    show assemblePrimePowerDigitFiltration S n b X ⊞₂ assemblePrimePowerDigitFiltration S n e Y = _
    rw [cone_box_comm, s2]
  rw [hWeightedIntegrandEstimate, cone_box_comm (assemblePrimePowerDigitFiltration S n x Λ) (assemblePrimePowerDigitFiltration S n y Λ'), ← s1, cone_box_comm (assemblePrimePowerDigitFiltration S n y X)]
  have hU := hCostLeMulLambda.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : DigitSampleSpace → ZMod (p ^ n)}, IsBoundedDecreasingDigitProfile n d → IsLocallyUniform Z →
      IsNonpositiveOnFixedPoints (assemblePrimePowerDigitFiltration S n d Z) ∧ IsFixedOverVariable Z (assemblePrimePowerDigitFiltration S n d Z) := fun hd integerNodeProjectiveConv ↦ (S.small_bias_cone_is_flat integerNodeProjectiveConv).2 _ (prime_power_assembly_mem_cone S hd)
  have hxe :=
    ((S.small_bias_cone_is_flat hU.joint_uniform_fst).2 _ (Cone.box (prime_power_assembly_mem_cone S hx) (prime_power_assembly_mem_cone S he))).1
  rw [(box_product_identities_of_indep hU.indep_generated_of_disjoint_supports (fix hx hU.joint_uniform_fst).1 (fix he hU.joint_uniform_fst).1 hxe (fix hx hU.joint_uniform_fst).2 (fix he hU.joint_uniform_fst).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, pairing_assemble_prime_power S hx he hU.joint_uniform_fst, pairing_assemble_prime_power S hy hb hU.snd]

omit [W.IsDense] in
private theorem assemble_prime_power_depth_zero d F : assemblePrimePowerDigitFiltration S 0 d F = 0 := by
  simp [assemblePrimePowerDigitFiltration, finsetBoxFold]

open Finset in
/-- The step valuations indexed by the overlap array sum to a profile pairing and a digitwise minimum correction. -/
private theorem overlap_valuation_sum_eq_profile_pairing (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ) :
    ∑ j ∈ range (n + 1), ∑ j' ∈ range (n + 1),
      (limitTowerPairing p n (buildLocalModel (max j j') (digitProfileOverlap p a c j j')) e + limitTowerPairing p n (buildLocalModel (min j j') (digitProfileOverlap p a c j j')) b) =
      limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) := overlap_valuation_eq_of_tail_formulas ha hc hb he hSecondProfileDominated (fun i μ ↦ profile_overlap_sum_left_tail ha hc i μ) (fun i μ ↦ profile_overlap_sum_right_tail ha hc i μ)
    (fun i μ ↦ profile_overlap_joint_tail_eq_min ha hc i μ)

/-- Bounds a filtration pairing from below using digit profile data and the relevant Fourier kernel. -/
private theorem fourier_pairing_lower_bound_of_ordered_profiles {x y : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y)
    (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    w :
    limitTowerPairing p n x e + limitTowerPairing p n y b ≤
      conePairing (assemblePrimePowerDigitFiltration S n x (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ assemblePrimePowerDigitFiltration S n y (windowLogLinearForm (g 1) ![E₁, E₂])) (projectiveDigitPair S n b e E₁ E₂ w) := by
  have hSecondProfileDominated := fun i μ hμ ↦ (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [limitTowerPairing, Finset.range_zero, Finset.sum_empty, add_zero, projectiveDigitPair, indexedStep]
    rw [assemble_prime_power_depth_zero S, assemble_prime_power_depth_zero S, assemble_prime_power_depth_zero S, assemble_prime_power_depth_zero S, box_zero_left]
    simp
  by_cases hF : IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])
  · rw [paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF]
    have hU := joint_uniform_matrix_rows hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : DigitSampleSpace → ZMod (p ^ n)}, IsBoundedDecreasingDigitProfile n d → IsLocallyUniform Z →
        IsNonpositiveOnFixedPoints (assemblePrimePowerDigitFiltration S n d Z) ∧ IsFixedOverVariable Z (assemblePrimePowerDigitFiltration S n d Z) := fun hd integerNodeProjectiveConv ↦ (S.small_bias_cone_is_flat integerNodeProjectiveConv).2 _ (prime_power_assembly_mem_cone S hd)
    have hxb :=
      ((S.small_bias_cone_is_flat hU.joint_uniform_fst).2 _ (Cone.box (prime_power_assembly_mem_cone S hx) (prime_power_assembly_mem_cone S hb))).1
    rw [(box_product_identities_of_indep hU.indep_generated_of_disjoint_supports (fix hx hU.joint_uniform_fst).1 (fix hb hU.joint_uniform_fst).1 hxb (fix hx hU.joint_uniform_fst).2 (fix hb hU.joint_uniform_fst).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, pairing_assemble_prime_power S hx hb hU.joint_uniform_fst, pairing_assemble_prime_power S hy he hU.snd]
    exact profile_pairing_cross_le_parallel hx hy hb he hyx hSecondProfileDominated
  · exact (graded_slice_eq_projector_image S hn hx hy hyx hb he hSecondProfileDominated hE g hg hF).ge

open Finset in
/-- The overlap decomposition reconstructs the first assembled filtration by taking the step cutoff from its first index. -/
private theorem box_sum_overlap_left_eq_assembly (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E} (hE : IsLocallyUniform E) :
    (finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1)) fun j' ↦ S.G (digitProfileOverlap p a c j j') n j E) =
      assemblePrimePowerDigitFiltration S n a E := by
  have hγ : ∀ j j', IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := is_small_bias_profile_overlap ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), IsSupportedDigitWeight p γ → l ≤ n → ∀ E : DigitSampleSpace → ZMod (p ^ n),
      Cone (S.small_bias_family n E) (S.G γ n l E) := fun γ l hγ' hl E ↦ Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.small_bias_cone_is_flat hE).1
  rw [finset_box_range_succ_head hK (g := fun j ↦ finsetBoxFold (range (n + 1)) fun j' ↦ S.G (digitProfileOverlap p a c j j') n j E) n
    fun j hj ↦ finset_box_mem_flat_subcone hK fun j' _ ↦ gen _ _ (hγ _ _) hj E]
  rw [FiniteDigitModels.filtration_convolution_eq_zero (s := range (n + 1)) (u := fun j' ↦ S.G (digitProfileOverlap p a c 0 j') n 0 E)
    fun j' _ ↦ S.lifted_level_zero (hγ _ _) hE, box_zero_left]
  unfold assemblePrimePowerDigitFiltration
  refine DigitFiltrations.finset_box_fold_congr_on fun m hm ↦ ?_
  simp only [mem_range] at hm
  rw [sum_profile_overlap_row ha hc m, S.partial_digit_finset_sum_eq_box (fun j' _ ↦ hγ _ _) (by omega) hE]

open Finset in
/-- The overlap decomposition reconstructs the second assembled filtration by taking the step cutoff from its second index. -/
private theorem box_sum_overlap_right_eq_assembly (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E} (hE : IsLocallyUniform E) :
    (finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1)) fun j' ↦ S.G (digitProfileOverlap p a c j j') n j' E) =
      assemblePrimePowerDigitFiltration S n c E := by
  have hγ : ∀ j j', IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := is_small_bias_profile_overlap ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), IsSupportedDigitWeight p γ → l ≤ n → ∀ E : DigitSampleSpace → ZMod (p ^ n),
      Cone (S.small_bias_family n E) (S.G γ n l E) := fun γ l hγ' hl E ↦ Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.small_bias_cone_is_flat hE).1
  rw [finset_box_comm_of_mem_flat hK (range (n + 1)) (range (n + 1))
    (f := fun j j' ↦ S.G (digitProfileOverlap p a c j j') n j' E) fun j _ j' hj' ↦ gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [finset_box_range_succ_head hK (g := fun j' ↦ finsetBoxFold (range (n + 1)) fun j ↦ S.G (digitProfileOverlap p a c j j') n j' E) n
    fun j' hj' ↦ finset_box_mem_flat_subcone hK fun j _ ↦ gen _ _ (hγ _ _) hj' E]
  rw [FiniteDigitModels.filtration_convolution_eq_zero (s := range (n + 1)) (u := fun j ↦ S.G (digitProfileOverlap p a c j 0) n 0 E)
    fun j _ ↦ S.lifted_level_zero (hγ _ _) hE, box_zero_left]
  unfold assemblePrimePowerDigitFiltration
  refine DigitFiltrations.finset_box_fold_congr_on fun m hm ↦ ?_
  simp only [mem_range] at hm
  rw [sum_profile_overlap_col ha hc m, S.partial_digit_finset_sum_eq_box (fun j _ ↦ hγ _ _) (by omega) hE]

open Finset in
/-- The box of two assembled filtrations decomposes into paired steps weighted by the profile overlap array. -/
private theorem box_assembly_eq_box_sum_overlap (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform (commonRefinement L L')) :
    assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L' = finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1))
      fun j' ↦ S.G (digitProfileOverlap p a c j j') n j L ⊞₂ S.G (digitProfileOverlap p a c j j') n j' L' := by
  obtain ⟨ℒ, hCommonFlatSubcone, h₁, h₂⟩ := weighted_basis_pair_mem_of_unit_pairs S hU
  have hγ : ∀ j j', IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := is_small_bias_profile_overlap ha hc
  have m₁ : ∀ j ∈ range (n + 1), ∀ j', S.G (digitProfileOverlap p a c j j') n j L ∈ ℒ := fun j hj j' ↦
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ range (n + 1), ∀ j, S.G (digitProfileOverlap p a c j j') n j' L' ∈ ℒ := fun j' hj' j ↦
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← box_sum_overlap_left_eq_assembly S ha hc hU.joint_uniform_fst, ← box_sum_overlap_right_eq_assembly S ha hc hU.snd,
    ← IsFlatSubcone.finset_box_fold_pointwise_box hCommonFlatSubcone (fun j hj ↦ finset_box_mem_flat_subcone hCommonFlatSubcone fun j' _ ↦ m₁ j hj j')
      (fun j _ ↦ finset_box_mem_flat_subcone hCommonFlatSubcone fun j' hj' ↦ m₂ j' hj' j)]
  refine DigitFiltrations.finset_box_fold_congr_on fun j hj ↦ ?_
  exact (IsFlatSubcone.finset_box_fold_pointwise_box hCommonFlatSubcone (fun j' _ ↦ m₁ j hj j') (fun j' hj' ↦ m₂ j' hj' j)).symm

private theorem restrict_profile_overlap_eq_self (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) j j' :
    restrictToDigitInterval p (digitProfileOverlap p a c j j') = digitProfileOverlap p a c j j' := by
  funext μ
  rw [restrict_digit_interval_apply]
  split_ifs with hμ
  · rfl
  · exact ((is_small_bias_profile_overlap ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem bounded_decreasing_step_profile {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j}
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) := by
  refine ⟨fun m ↦ ?_, ⟨B, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm' ↦ ?_⟩
  · unfold buildLocalModel; split_ifs
    · exact hm
    · exact measurable_const
  · unfold buildLocalModel; split_ifs
    · exact hB μ
    · simp
  · unfold buildLocalModel; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold buildLocalModel; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem dist_at_prime_product_le {γ} {j j'} (h : j' ≤ j) i μ :
    buildLocalModel j' γ i μ ≤ buildLocalModel j γ i μ := by
  unfold buildLocalModel; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

open Matrix Finset in
/-- A profile valuation plus its digitwise overlap correction bounds the pairing with an interleaved projective filtration from below. -/
theorem profile_overlap_le_adapted_pairing (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) ≤
      conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (projectiveDigitPair S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := joint_uniform_matrix_rows hE g hg
  have hSecondProfileDominated := fun i μ hμ ↦ (hint i μ hμ).1
  rw [box_assembly_eq_box_sum_overlap S ha hc hU, cone_pairing_comm, ← overlap_valuation_sum_eq_profile_pairing ha hc hb he hSecondProfileDominated]
  refine le_trans ?_ (pairing_finset_box_fold _ _ _)
  refine sum_le_sum fun j hj ↦ le_trans ?_ (pairing_finset_box_fold _ _ _)
  refine sum_le_sum fun j' hj' ↦ ?_
  simp only [mem_range] at hj hj'
  have hDigitWeightMeasurable := (is_small_bias_profile_overlap (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have hComparisonUpperBound := fun μ ↦
    calc digitProfileOverlap p a c j j' μ ≤ paddedDigitProfile p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ paddedDigitProfile p a c 0 μ := antitone_padded_digit_profile ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [paddedDigitProfile, ↓reduceIte]
        exact max_le_max ((cut_le_defining_term _ μ).trans (hA 0 μ)) ((cut_le_defining_term _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : DigitSampleSpace → ZMod (p ^ n)}, k ≤ n → IsLocallyUniform F →
      S.G (digitProfileOverlap p a c j j') n k F = assemblePrimePowerDigitFiltration S n (buildLocalModel k (digitProfileOverlap p a c j j')) F := fun hk hF ↦ by
    rw [assemble_prefix_eq_partial_digit S hDigitWeightMeasurable ⟨B, hComparisonUpperBound⟩ hk hF, restrict_profile_overlap_eq_self ha hc]
  rw [cone_pairing_comm, hbl (by omega) hU.joint_uniform_fst, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact fourier_pairing_lower_bound_of_ordered_profiles S (bounded_decreasing_step_profile hDigitWeightMeasurable hComparisonUpperBound (by omega)) (bounded_decreasing_step_profile hDigitWeightMeasurable hComparisonUpperBound (by omega))
      (fun i μ _ ↦ dist_at_prime_product_le h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, cone_box_comm]
    have hg' : IsUnit (of ![g 1, g 0]).det := by
      rw [det_fin_two] at hg ⊢
      have h' : of ![g 1, g 0] 0 0 * of ![g 1, g 0] 1 1 -
          of ![g 1, g 0] 0 1 * of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [of_apply, cons_val_zero, cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact fourier_pairing_lower_bound_of_ordered_profiles S (bounded_decreasing_step_profile hDigitWeightMeasurable hComparisonUpperBound (by omega)) (bounded_decreasing_step_profile hDigitWeightMeasurable hComparisonUpperBound (by omega))
      (fun i μ _ ↦ dist_at_prime_product_le h i μ) hb he hint hE (of ![g 1, g 0]) hg' w

open Finset in
/-- Filtrations at distinct projective points have an exact pairing given by a profile valuation and a digitwise overlap correction. -/
theorem pairing_eq_of_distinct_adapted_points (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ m, ∀ μ ∈ openDigitInterval p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {w} (hw : w ≠ v) :
    conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (projectiveDigitPair S n b e E₁ E₂ w) =
      limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have hSecondProfileDominated := fun i μ hμ ↦ (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [limitTowerPairing, range_zero, sum_empty, add_zero, projectiveDigitPair, indexedStep]
    rw [assemble_prime_power_depth_zero S, assemble_prime_power_depth_zero S, assemble_prime_power_depth_zero S, assemble_prime_power_depth_zero S, box_zero_left]
    simp
  have hnot : ¬ IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, hProjectiveCoordinateRelation⟩ := exists_unit_projective_coordinate_change (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := exists_sample_of_joint_uniform_pair (projective_pair_uniform_and_equivalent (p := p) hE v).1 0 1
    have hIntersectionComparison := hu ω
    have hComplementaryIdentity := hu' ω
    have hz : zmodBaseDigit p 0 (0 : ZMod (p ^ n)) = 0 := by simp [lowest_digit_eq_reduction]
    rw [h1, hz, mul_zero] at hIntersectionComparison
    rw [hProjectiveCoordinateRelation] at hComplementaryIdentity
    simp only [h1, h2, mul_one, mul_zero, add_zero] at hComplementaryIdentity
    rw [hIntersectionComparison] at hComplementaryIdentity
    exact (mul_ne_zero u'.ne_zero (first_digit_ne_zero_of_isUnit hn β.isUnit)) hComplementaryIdentity.symm
  rw [graded_slice_eq_projector_image S hn ha hc hca hb he hSecondProfileDominated hE g hg hnot]
  exact profile_pairing_swap_eq_add_overlap ha hc hb he hca hSecondProfileDominated

end ShuktaAnalysis.Cone
