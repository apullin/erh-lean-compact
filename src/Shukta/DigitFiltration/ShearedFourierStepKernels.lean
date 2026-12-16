module

public import Shukta.DigitFiltration.FractionalProjectiveSteps
public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
public import Shukta.DigitFiltration.QuarticDigitBoxEstimates
public import Mathlib

/-! Computes adapted overlap pairings, bounds splitting and balanced shift energies using mismatch probabilities, and controls normalized Fourier kernels and lifted shear midpoints through clipped profiles. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.DigitProfilePairing ShuktaAnalysis.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

private theorem first_digit_ne_zero_of_isUnit (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    zmodBaseDigit p 0 x ≠ 0 := by
  cases n with
  | zero => omega
  | succ n => exact (is_unit_iff_lowest_digit_ne_zero x).1 hx

private theorem pairing_assemble_boxes {L R : DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform (commonRefinement L R))
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) :
    conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c R)
      (assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e R) =
      limitTowerPairing p n a b + limitTowerPairing p n c e := by
  obtain ⟨_, _, _, _, orth⟩ := S.exists_flat_cone_orthogonal_digit_parts (IsLocallyUniform.uniform_fin_two_tuple_of_pair hU)
  refine Eq.trans (OrthogonalFiltrationGeometry.pairing_box_eq_of_orthogonal_cones (small_bias_cone_pairing_property S) (small_bias_cone_pairing_property S)
    (fun x hx y hy ↦ orth 0 1 x y (by decide) hx hy)
    (prime_power_assembly_mem_cone S ha) (prime_power_assembly_mem_cone S hb)
    (prime_power_assembly_mem_cone S hc) (prime_power_assembly_mem_cone S he)) ?_
  rw [pairing_assemble_prime_power S ha hb hU.joint_uniform_fst, pairing_assemble_prime_power S hc he hU.snd]

section OrderedProfiles

variable {x y : ℕ → ℝ → ℝ≥0}
  (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y)
  (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ)
  (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
  (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) (w : OnePoint (ZMod p))

include hx hy hyx hb he hE hg

private theorem graded_slice_eq_projector_image
    (hbe : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    (hw : 0 < n → ¬ IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])) :
    conePairing (assemblePrimePowerDigitFiltration S n x (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ assemblePrimePowerDigitFiltration S n y (windowLogLinearForm (g 1) ![E₁, E₂])) (projectiveDigitPair S n b e E₁ E₂ w) =
      limitTowerPairing p n x e + limitTowerPairing p n y b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [limitTowerPairing, projectiveDigitPair, indexedStep, assemblePrimePowerDigitFiltration]
  obtain ⟨α, β, γ, δ, hL, hL', hdet⟩ := exists_unit_det_in_projective_coords g hg E₁ E₂ w
  let reduce := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  have digit (x : ZMod (p ^ n)) : zmodBaseDigit p 0 x = reduce x := by
    simp only [lowest_digit_eq_reduction, reduce, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hβ : IsUnit β := by
    apply isUnit_of_first_digit_ne_zero
    rw [digit]
    intro h0
    have hα : reduce α ≠ 0 := by
      have h := first_digit_ne_zero_of_isUnit hn hdet
      rw [digit, map_sub, map_mul, map_mul, h0, zero_mul, sub_zero] at h
      exact left_ne_zero_of_mul h
    refine hw hn ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω ↦ ?_⟩
    simp only [hL, digit, map_add, map_mul, h0, zero_mul, add_zero, Units.val_mk0]
  let X := projectiveLinearDigit E₁ E₂ w
  let Y := projectiveComplementDigit E₁ E₂ w
  have hXY : IsLocallyUniform (commonRefinement X Y) := (projective_pair_uniform_and_equivalent hE w).1
  obtain ⟨Δ, hΔ⟩ := hdet
  let L : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ β * Y ω + α * X ω
  let R : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ γ * X ω + δ * Y ω
  have row₀ : windowLogLinearForm (g 0) ![E₁, E₂] = L :=
    funext fun ω ↦ (hL ω).trans (add_comm ..)
  have row₁ : windowLogLinearForm (g 1) ![E₁, E₂] = R := funext hL'
  have hU := FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)
  rw [row₀, row₁] at hU ⊢
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Δ⁻¹).isUnit).neg
  have left := assemble_box_eq_of_unit_shear S hy hx 0 (by simpa using hyx) hβ'.unit (δ * ↑Δ⁻¹) hU.swap
  have right := assemble_box_eq_of_unit_shear S he hb 0 (by simpa using hbe) hβ.unit α hXY.swap
  simp only [Fin.val_zero, pow_zero, one_mul, IsUnit.unit_spec] at left right
  have helim : (fun ω ↦ -(β * ↑Δ⁻¹) * R ω + δ * ↑Δ⁻¹ * L ω) = X := by
    funext ω
    dsimp [L, R]
    have hInv : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ, Units.inv_mul]
    linear_combination X ω * hInv
  rw [helim] at left
  rw [projectiveDigitPair, indexedStep, cone_box_comm _ (assemblePrimePowerDigitFiltration S n e Y), ← right,
    cone_box_comm _ (assemblePrimePowerDigitFiltration S n y R), ← left, cone_box_comm _ (assemblePrimePowerDigitFiltration S n x L)]
  exact pairing_assemble_boxes S (WeightedDigitAssembly.joint_uniform_add_left hXY.swap hβ.unit α) hx hy he hb

/-- Bounds a filtration pairing from below using digit profile data and the relevant Fourier kernel. -/
private theorem fourier_pairing_lower_bound_of_ordered_profiles
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) :
    limitTowerPairing p n x e + limitTowerPairing p n y b ≤
      conePairing (assemblePrimePowerDigitFiltration S n x (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ assemblePrimePowerDigitFiltration S n y (windowLogLinearForm (g 1) ![E₁, E₂])) (projectiveDigitPair S n b e E₁ E₂ w) := by
  have hbe := fun i μ hμ ↦ (hint i μ hμ).1
  by_cases hF : IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])
  · rw [paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF]
    rw [pairing_assemble_boxes S (FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)) hx hy hb he]
    exact profile_pairing_cross_le_parallel hx hy hb he hyx hbe
  · exact (graded_slice_eq_projector_image S hx hy hyx hb he hE g hg w hbe (fun _ ↦ hF)).ge

end OrderedProfiles

omit [W.IsDense] in
private theorem partial_digit_mem {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) :
    Cone (S.small_bias_family n E) (S.G γ n j E) :=
  Cone.gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

open Finset in
/-- Reconstructs an assembly from an array whose row sums are its successive digit weights. -/
private theorem box_sum_overlap_left_eq_assembly {E} (hE : IsLocallyUniform E)
    {γ : ℕ → ℕ → ℝ → ℝ≥0} (hγ : ∀ j k, IsSupportedDigitWeight p (γ j k))
    (hrow : ∀ m, restrictToDigitInterval p (a m - a (m + 1)) = ∑ k ∈ range (n + 1), γ (m + 1) k) :
    (finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n j E) =
      assemblePrimePowerDigitFiltration S n a E := by
  have flat := (S.small_bias_cone_is_flat hE).1
  rw [finset_box_range_succ_head flat _ fun j hj ↦
    flat.finset_box_fold_mem_cone fun k _ ↦ partial_digit_mem S (hγ j k) hj,
    finset_box_fold_eq_zero (u := fun k ↦ S.G (γ 0 k) n 0 E) fun k _ ↦ S.lifted_level_zero (hγ _ _) hE,
    box_zero_left, assemblePrimePowerDigitFiltration]
  exact DigitFiltrations.finset_box_fold_congr_on fun m hm ↦ by
    rw [hrow, S.partial_digit_finset_sum_eq_box (fun k _ ↦ hγ _ k) (mem_range.1 hm) hE]

open Finset in
/-- The box of two assembled filtrations decomposes into paired steps weighted by the profile overlap array. -/
private theorem box_assembly_eq_box_sum_overlap (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform (commonRefinement L L')) :
    assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L' = finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1))
      fun j' ↦ S.G (digitProfileOverlap p a c j j') n j L ⊞₂ S.G (digitProfileOverlap p a c j j') n j' L' := by
  obtain ⟨_, flat, h₁, h₂⟩ := weighted_basis_pair_mem_of_unit_pairs S hU
  have hγ := is_small_bias_profile_overlap (p := p) ha hc
  have m₁ j (hj : j ∈ range (n + 1)) k := h₁ _ (partial_digit_mem S (hγ j k) (by simpa using hj))
  have m₂ j k (hk : k ∈ range (n + 1)) := h₂ _ (partial_digit_mem S (hγ j k) (by simpa using hk))
  have right := box_sum_overlap_left_eq_assembly S hU.snd (fun k j ↦ hγ j k) (sum_profile_overlap_col ha hc)
  rw [← finset_box_comm_of_mem_flat flat _ _ (fun j _ k hk ↦ m₂ j k hk)] at right
  rw [← box_sum_overlap_left_eq_assembly S hU.joint_uniform_fst hγ (sum_profile_overlap_row ha hc), ← right,
    ← flat.finset_box_fold_pointwise_box (fun j hj ↦ flat.finset_box_fold_mem_cone fun j' _ ↦ m₁ j hj j')
      (fun j _ ↦ flat.finset_box_fold_mem_cone fun j' hj' ↦ m₂ j j' hj')]
  exact DigitFiltrations.finset_box_fold_congr_on fun j hj ↦
    (flat.finset_box_fold_pointwise_box (fun j' _ ↦ m₁ j hj j') (fun j' hj' ↦ m₂ j j' hj')).symm

open Matrix Finset in
/-- A profile valuation plus its digitwise overlap correction bounds the pairing with an interleaved projective filtration from below. -/
theorem profile_overlap_le_adapted_pairing (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) ≤
      conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (projectiveDigitPair S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)
  have hbe := fun i μ hμ ↦ (hint i μ hμ).1
  rw [box_assembly_eq_box_sum_overlap S ha hc hU, cone_pairing_comm,
    ← overlap_valuation_eq_of_tail_formulas ha hc hb he hbe
      (profile_overlap_sum_left_tail ha hc) (profile_overlap_sum_right_tail ha hc) (profile_overlap_joint_tail_eq_min ha hc)]
  refine le_trans ?_ (pairing_finset_box_fold _ _ _)
  refine sum_le_sum fun j hj ↦ le_trans ?_ (pairing_finset_box_fold _ _ _)
  refine sum_le_sum fun j' hj' ↦ ?_
  simp at hj hj'
  have hγ := is_small_bias_profile_overlap (p := p) ha hc j j'
  obtain ⟨B, hB⟩ := hγ.1.2
  have hBound : ∃ B, ∀ μ, digitProfileOverlap p a c j j' μ ≤ B := ⟨B, fun μ ↦ by
    by_cases hμ : μ ∈ openDigitInterval p
    · exact hB ⟨μ, ⟨hμ.1.le, hμ.2⟩, rfl⟩
    · simp [hγ.2 μ hμ]⟩
  have assemble {k} {F} (hk : k ≤ n) (hF : IsLocallyUniform F) :=
    assemble_prefix_eq_partial_digit S hγ.1.1 hBound hk hF
  rw [restrict_digit_eq_of_zero_outside hγ.2] at assemble
  rw [cone_pairing_comm, ← assemble hj hU.joint_uniform_fst, ← assemble hj' hU.snd]
  have step {k} (hk : k ≤ n) := is_bounded_decreasing_prefix_profile hγ.1.1 hBound hk
  have lower {i k} (hi : i ≤ n) (hk : k ≤ n) (h : k ≤ i) :=
    fourier_pairing_lower_bound_of_ordered_profiles S (step hi) (step hk)
      (fun m μ _ ↦ by
        unfold buildLocalModel
        bound) hb he hE
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact lower hj hj' h g hg w hint
  · rw [max_eq_right h, min_eq_left h, cone_box_comm]
    exact lower hj' hj h (g.submatrix (Equiv.swap 0 1) id) (by
      simpa [det_permute, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] using hg.neg) w hint

open Finset in
/-- Filtrations at distinct projective points have an exact pairing given by a profile valuation and a digitwise overlap correction. -/
theorem pairing_eq_of_distinct_adapted_points (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ m, ∀ μ ∈ openDigitInterval p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {w} (hw : w ≠ v) :
    conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (projectiveDigitPair S n b e E₁ E₂ w) =
      limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have hbe := fun i μ hμ ↦ (hint i μ hμ).1
  rw [graded_slice_eq_projector_image S ha hc hca hb he hE g hg w hbe (by
    rintro hn ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, hchange⟩ := exists_unit_projective_coordinate_change (E₁ := E₁) (E₂ := E₂) hw.symm
    obtain ⟨ω, h₀, h₁⟩ := exists_sample_of_joint_uniform_pair (projective_pair_uniform_and_equivalent hE v).1 0 1
    apply mul_ne_zero u'.ne_zero (first_digit_ne_zero_of_isUnit hn β.isUnit)
    simpa [hchange, h₀, h₁, zmodBaseDigit] using (hu' ω).symm.trans (hu ω))]
  exact profile_pairing_swap_eq_add_overlap ha hc hb he hca hbe

end ShuktaAnalysis.Cone
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open ShuktaAnalyticData in
/-- Partition distances and coordinate mismatch probabilities bound the error of splitting a digit filtration after convolution with the support complements. -/
theorem ShuktaAnalyticData.dist_split_digits_le_of_prob_bounds (w : ShuktaAnalyticData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (hShiftNonneg : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset RichIndex} (hd : Disjoint I I') {Γ Γ' : Type} {Z : DigitSampleSpace → Γ} {X' : DigitSampleSpace → Γ'} (hSideVariableLocal : Loc Z)
    (hScaledPowerMono : Loc X') (integerNodeProjectiveConv : IsDeterminedBy Z (restrictDigitCoordinates I)) (hZ' : IsDeterminedBy (restrictDigitCoordinates I) Z) (hX : IsDeterminedBy X' (restrictDigitCoordinates I')) (hX' : IsDeterminedBy (restrictDigitCoordinates I') X')
    {Θ correctionSampleType : Type} [Fintype Θ] [Fintype correctionSampleType] {F F' : DigitSampleSpace → σ → ZMod ((P : ℕ) ^ n)} {Q : DigitSampleSpace → Θ} {Q' : DigitSampleSpace → correctionSampleType}
    (hU : IsLocallyUniform (commonRefinement (commonRefinement F Q) (commonRefinement F' Q'))) {η₁ : ℝ}
    (h₁ : dist (kernelPartitionFiltration (w.core P).W' Z) (kernelPartitionFiltration (w.core P).W' (commonRefinement F Q)) ≤ η₁)
    (h₁' : dist (kernelPartitionFiltration (w.core P).W' X') (kernelPartitionFiltration (w.core P).W' (commonRefinement F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, uniformEventProb (fun o ↦ F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, uniformEventProb (fun o ↦ F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.assembleDigitBox P n A (fun α o ↦ F o α + F' o α) ⊞₂ θ • kernelPartitionFiltration (w.A.res P) X') ⊞₂ T • kernelPartitionFiltration (w.A.res P) Z) ⊞₂
        T • digitSupportComplement (w.A.res P) I) ⊞₂ θ • digitSupportComplement (w.A.res P) I')
      (w.assembleDigitBox P n (fun α i μ ↦ min (A α i μ) θ) (fun α o ↦ F o α) ⊞₂
        w.assembleDigitBox P n (fun α i μ ↦ A α i μ - θ) (fun α o ↦ F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * entropyMismatchRadius (2 * τ') (n * Real.log P)) := by
  have hCarrylessPairUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 hU).1).1
  have hSecondDigitsUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 hU).2.1).1
  have hWitnessEstimate : ∀ α, IsBoundedDecreasingDigitProfile n (fun i μ ↦ min (A α i μ) θ) := fun α ↦
    ⟨fun m ↦ (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ ↦ min_le_right _ _⟩,
      fun m μ ↦ min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm ↦ funext fun μ ↦ by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, IsBoundedDecreasingDigitProfile n (fun i μ ↦ A α i μ - θ) := fun α ↦
    ⟨fun m ↦ ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ ↦ tsub_le_self.trans (hShiftNonneg α m μ)⟩,
      fun m μ ↦ tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm ↦ funext fun μ ↦ by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := multidigit_projection_dist_le_coupling (w.sys P hP) hWitnessEstimate (ϱ := ϱ)
    (fun α i μ ↦ (min_le_left _ _).trans (hShiftNonneg α i μ)) hCarrylessPairUniform hSideVariableLocal hMismatchToleranceNonneg hτ₁ hf
  have h₂' := multidigit_projection_dist_le_coupling (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ ↦ tsub_le_self.trans (hShiftNonneg α i μ)) hSecondDigitsUniform hScaledPowerMono hMismatchToleranceNonneg hτ₁ hf'
  have key := dist_split_box_le_of_approx_partitions (w.sys P hP) hA (θ := θ) (fun α μ _ ↦ hT α μ) hd integerNodeProjectiveConv hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP,
    ← (w.core P).core_map_partitionFiltration hScaledPowerMono, ← (w.core P).core_map_partitionFiltration hSideVariableLocal, ← level_slice_support_complement (w.core P) I, ← level_slice_support_complement (w.core P) I',
    ← (w.core P).core_map_smul, ← (w.core P).core_map_smul, ← (w.core P).core_map_smul, ← (w.core P).core_map_smul,
    ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← (w.core P).core_map_box,
    ← (w.core P).core_map_box, (w.core P).isometry_core_filtration_map.dist_eq]
  exact key

end ShuktaAnalysis
namespace ShuktaAnalysis

private theorem sq_sub_restrict_digit_interval_le p f g μ :
    ((restrictToDigitInterval p f μ : ℝ) - restrictToDigitInterval p g μ) ^ 2 ≤ ((f μ : ℝ) - g μ) ^ 2 := by
  by_cases hm : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p
  · simp [restrictToDigitInterval, hm]
  · simp [restrictToDigitInterval, hm, sq_nonneg]

open Set Shukta NNReal in
/-- The error between restricted digit functions is bounded by their squared difference integrated against logarithmic measure. -/
private theorem digit_error_le_log_integral (p : ℕ) [Fact p.Prime] {f g : ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (hf : Measurable f) (hg : Measurable g) (hC : ∀ μ, f μ ≤ C ∧ g μ ≤ C)
    (hs : ∀ μ, (f μ ≠ 0 ∨ g μ ≠ 0) → μ ∈ Icc lo hi) :
    DigitFiltrationSynthesis.digitWeightDistSq p (restrictToDigitInterval p f) (restrictToDigitInterval p g) ≤
      ∫ μ in Ioi (0 : ℝ), ((f μ : ℝ) - g μ) ^ 2 / μ := by
  set G : ℝ → ℝ := fun μ ↦ ((f μ : ℝ) - g μ) ^ 2 / μ with hG
  have hMellinTermsMeasurable : Measurable G := by
    exact ((hf.coe_nnreal_real.sub hg.coe_nnreal_real).pow_const 2).div measurable_id
  have hVanishing : ∀ μ ∉ Icc lo hi, G μ = 0 := by
    intro μ hμ
    have h1 : f μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inl h))
    have h2 : g μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inr h))
    simp [hG, h1, h2]
  have hIntegrability : Integrable G := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hVanishing
    refine Measure.integrableOn_of_bounded (M := C ^ 2 / lo) (by simp) hMellinTermsMeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with μ hμ
    have hMuPositive := lt_of_lt_of_le hlo hμ.1
    have hNonnegOrNonzero := (f μ).coe_nonneg
    have hg0 := (g μ).coe_nonneg
    have hfC := (hC μ).1
    have hConeLimitMem := (hC μ).2
    have habs : |(f μ : ℝ) - g μ| ≤ C := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hsq : ((f μ : ℝ) - g μ) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hMuPositive.le)]
    calc ((f μ : ℝ) - g μ) ^ 2 / μ ≤ C ^ 2 / μ := div_le_div_of_nonneg_right hsq hMuPositive.le
      _ ≤ C ^ 2 / lo := div_le_div_of_nonneg_left (sq_nonneg _) hlo hμ.1
  have hNormalizedMeasureIdentification : DigitFiltrations.logDigitMeasure p = (volume.restrict (Ico (1 : ℝ) p)).withDensity
      (fun μ ↦ ((μ⁻¹).toNNReal : ENNReal)) := rfl
  have hdm := measurable_inv.real_toNNReal
  unfold DigitFiltrationSynthesis.digitWeightDistSq
  rw [hNormalizedMeasureIdentification, integral_withDensity_eq_integral_smul hdm]
  have hsub : Ico (1 : ℝ) p ⊆ Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le one_pos hμ.1
  calc ∫ μ in Ico (1 : ℝ) p, (μ⁻¹).toNNReal • ((restrictToDigitInterval p f μ : ℝ) - restrictToDigitInterval p g μ) ^ 2
      ≤ ∫ μ in Ico (1 : ℝ) p, G μ := by
        refine integral_mono_of_nonneg ?_ hIntegrability.integrableOn ?_
        · exact Filter.Eventually.of_forall fun μ ↦ by
            dsimp only [Pi.zero_apply]
            rw [smul_def, smul_eq_mul]; exact mul_nonneg (coe_nonneg _) (sq_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
          have hMuPositive := hsub hμ
          rw [smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.2 hMuPositive.le), hG]
          simp only
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (sq_sub_restrict_digit_interval_le p f g μ) (inv_nonneg.2 hMuPositive.le)
    _ ≤ ∫ μ in Ioi (0 : ℝ), G μ := by
        refine setIntegral_mono_set hIntegrability.integrableOn ?_ hsub.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
        exact div_nonneg (sq_nonneg _) (le_of_lt hμ)

/-- The digit profile error is bounded by the sum of the squared logarithmic integral errors of the individual levels. -/
theorem profile_error_le_sum_log_integrals (p n : ℕ) [Fact p.Prime] {a b : ℕ → ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) (hC : ∀ i μ, a i μ ≤ C ∧ b i μ ≤ C)
    (hs : ∀ i μ, (a i μ ≠ 0 ∨ b i μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    Cone.submoduleDimensionGap p n a b ≤ ∑ i ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a i μ : ℝ) - b i μ) ^ 2 / μ := by
  unfold Cone.submoduleDimensionGap
  exact Finset.sum_le_sum fun i _ ↦ digit_error_le_log_integral p hlo (ha i) (hb i) (hC i) (hs i)

open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem bounded_decreasing_digit_profile_zero n : IsBoundedDecreasingDigitProfile n 0 :=
  ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩


open Function in
theorem uniform_family_comp_injective {τ} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Injective i) {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α ↦ E α o) :
    IsLocallyUniform fun o β ↦ E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β ↦ x (i β), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hf : Surjective f := fun y ↦
    ⟨extend i y 0, funext fun β ↦ hi.extend_apply y 0 β⟩
  exact hE.comp (equal_fiber_sizes_of_surjective_add_hom f hf)

theorem uniform_of_joint_uniform_digits {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α ↦ E α o) α :
    IsLocallyUniform (E α) :=
  (locally_uniform_pi_iff.mp hE).1 α

open ZMod in
theorem zmod_truncate_eq_cast_hom {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    reducedSubspaceHom (P : ℕ) j x = castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [castHom_apply, cast_eq_val]; rfl


open ZMod in
theorem lower_truncation_uniform {P : Nat.Primes} {j n} (hjn : j ≤ n) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α ↦ E α o) : IsLocallyUniform fun o α ↦ reducedSubspaceHom (P : ℕ) j (E α o) := by
  let g := castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α ↦ g (x α), map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp }
  have hf : Function.Surjective f := fun y ↦
    ⟨fun α ↦ (ringHom_surjective g (y α)).choose,
      funext fun α ↦ (ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (equal_fiber_sizes_of_surjective_add_hom f hf)
  have e : (fun o α ↦ reducedSubspaceHom (P : ℕ) j (E α o)) = f ∘ fun o α ↦ E α o := by
    funext o α; exact zmod_truncate_eq_cast_hom hjn _
  rw [e]; exact this


/-- A profile supported through a smaller digit order gives the same filtration after reducing the residue variables to that order. -/
theorem ShuktaAnalyticData.digit_filtration_eq_reduce_order (w : ShuktaAnalyticData) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsBoundedDecreasingDigitProfile j (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α ↦ E α o) :
    w.assembleDigitBox P n a E = w.assembleDigitBox P j a (fun α o ↦ reducedSubspaceHom (P : ℕ) j (E α o)) := by
  unfold ShuktaAnalyticData.assembleDigitBox
  congr 1
  funext α
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h
  · exact congrArg _ (Cone.assemble_prime_power_eq_reduction (w.sys P h) (ha α) hjn (uniform_of_joint_uniform_digits hE α)).2
  · rfl

end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)


theorem restrictToDigitInterval_eq_self {p : ℕ} (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : restrictToDigitInterval p γ = γ := by
  rw [restrictToDigitInterval, hW.1 p, Set.indicator_eq_self]
  exact fun μ h => (hγ μ h).imp_right (·.trans_le hlo)

theorem integral_logDigitMeasure_eq_div {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logDigitMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [DigitWeightTrim.integral_logDigitMeasure_eq_Ico, ← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioi]
  congr 1 with μ
  by_cases h : f μ = 0
  · simp [Set.indicator_apply, h]
  obtain ⟨h1, h2⟩ := hf μ h
  simp [h1.le, h2, one_pos.trans h1, div_eq_inv_mul]




/-- Logarithmic inner product of two n-level digit profiles integrated against dμ / μ on (0, ∞). -/
def logProfilePairing (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * b m μ / μ

/-- Logarithmic total valuation of an n-level digit profile integrated against dμ / μ on (0, ∞). -/
def logTotalValuation (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) / μ

theorem coneDigitPairing_eq_logProfilePairing {p : ℕ} [Fact p.Prime] (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.limitTowerPairing p n a b = logProfilePairing n a b := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [restrictToDigitInterval_eq_self hW hlo (ha m), restrictToDigitInterval_eq_self hW hlo (hb m)]
  exact integral_logDigitMeasure_eq_div fun μ hμ => (ha m μ (by simp_all)).imp_right (·.trans_le hlo)

/-- Updates the i-th residue pattern coordinate by adding s times the j-th coordinate. -/
def shearResidueTuple {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (s : ZMod m) :
    σ → DigitSampleSpace → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

/-- Sums the prime-p cone self-pairings across a finite family of digit profiles. -/
def sumConeSelfPairing (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.limitTowerPairing p n (b α) (b α)

/-- Sums the prime-p cone total valuations across a finite family of digit profiles. -/
def sumConeTotalValuation (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.totalValuation p n (b α)

/-- Sums over n levels the prime-p digit-interval integral of the difference between two profiles. -/
def restrictedProfileDiffSum (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Shukta.DigitFiltrationSynthesis.openDigitInterval p, ((a m μ : ℝ) - c m μ)

/-- Sums the logarithmic self-pairings across a finite family of digit profiles. -/
def sumLogSelfPairing (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, logProfilePairing n (b α) (b α)

/-- Sums the logarithmic total valuations across a finite family of digit profiles. -/
def sumLogTotalValuation (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, logTotalValuation n (b α)

/-- Sums over n levels the integral on (0, ∞) of the difference between two digit profiles. -/
def profileDiffIntegralSum (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

/-- Step weight of a step-box union truncated above 3 * hi / P and capped by s / S.f i. -/
def truncatedStepWeight (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

/-- Digit profile formed by shifting levels of a prime-truncated step-box union by k and rescaling. -/
def shiftedStepBoxProfile (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (MatchesOrbitActivity : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity).toNNReal) * (g.encodedInput i).indicator 1 μ

namespace ShiftedStepProfiles






end ShiftedStepProfiles


attribute [-instance] Shukta.PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}


end Flat











structure StepTruncationTransferData where
  h : ℕ
  D : ℕ
  intermModulus : ℕ
  neZero_stepH : NeZero h
  neZero_coarseD : NeZero D
  neZero_intermModulus : NeZero intermModulus
  neZero_coarse_mul_h_sq : NeZero (D * h ^ 2)

attribute [instance] StepTruncationTransferData.neZero_stepH StepTruncationTransferData.neZero_coarseD StepTruncationTransferData.neZero_intermModulus StepTruncationTransferData.neZero_coarse_mul_h_sq

namespace ScalarCarryProb

theorem uniformEventProb_mono_of_imp {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  MeasureTheory.measureReal_mono h


end ScalarCarryProb

end ShuktaAnalysis
end
end
end
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis
namespace StepBoxIntegral

/-- Weighted sum of indicator functions over the K logarithmic grid intervals of a scaled integral grid. -/
def stepIndicatorSum (g : IsScaledIntegral) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ

theorem stepIndicatorSum_mul (g : IsScaledIntegral) (u v : ℕ → ℝ) (μ : ℝ) :
    stepIndicatorSum g u μ * stepIndicatorSum g v μ = stepIndicatorSum g (fun i => u i * v i) μ := by
  unfold stepIndicatorSum
  by_cases h : ∀ i < g.K, μ ∉ g.encodedInput i
  · simp [grid_indicator_sum_eq_zero g _ h]
  push_neg at h
  rcases h with ⟨i, hi, h⟩
  simp [grid_indicator_sum_eq_of_mem g _ hi h]

/-- Computes the logarithmic integral of a grid step-indicator sum over (0, ∞). -/
theorem setIntegral_stepIndicatorSum_div (g : IsScaledIntegral) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), stepIndicatorSum g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h : ∀ i μ, u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ = (g.encodedInput i).indicator (fun μ => u i / μ) μ :=
    fun i μ => by by_cases h : μ ∈ g.encodedInput i <;> simp [h]
  have h0 := fun x => mul_pos g.base_scale_pos (Real.exp_pos x)
  have hI : ∀ i : ℕ, IntegrableOn (fun μ : ℝ => u i / μ) (g.encodedInput i) :=
    fun i => (continuousOn_const.div continuousOn_id fun x hx => ((h0 _).trans_le hx.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp [stepIndicatorSum, Finset.sum_div, Finset.mul_sum, h]
  rw [integral_finsetSum _ fun i _ => ((hI i).integrable_indicator measurableSet_Ioc).integrableOn]
  unfold IsScaledIntegral.encodedInput
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (h0 _).le)),
    ← intervalIntegral.integral_of_le ((fun i =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.log_step_pos])) g.base_scale_pos.le) i)]
  simp [div_eq_mul_inv]
  rw [integral_inv_of_pos (h0 _) (h0 _), mul_div_mul_left _ _ g.base_scale_pos.ne', ← Real.exp_sub, Real.log_exp]
  ring

/-- Evaluates the telescoping triangular difference sum over range n to φ * f. -/
theorem sum_triangular_step_diff_eq (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    all_goals aesop
  · rw [hφ h, one_mul, Finset.sum_congr rfl fun m _ => show _ = if m < f then (1 : ℝ) else 0 by
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      · simp [show f - (m + 1) = 0 by omega], Finset.sum_boole]
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by grind]
    simp

/-- Simplifies the grid-step product of the step-box weight coefficient with φ_i and f_i. -/
theorem stepBoxCoeff_mul_phi_mul_f {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (truncatedStepWeight g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold truncatedStepWeight
  by_cases hφ : S.φ i = 0
  · simp_all
  by_cases hf : S.f i = 0
  · simp_all
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · have h : (0 : ℝ) < S.f i := by positivity
    have key : ∀ x : ℝ, (S.f i : ℝ) * min x (s / S.f i) = min (S.f i * x) s := fun x => by
      rw [mul_min_of_nonneg _ _ h.le, mul_div_cancel₀ _ h.ne']
    grind
  grind

theorem valuation_pairing_eq_prime_factor_sum {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {MatchesOrbitActivity : ℝ} (hWitnessEstimate : 0 < MatchesOrbitActivity) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.valuationFiltrationPairingSum hi s P = MatchesOrbitActivity * (logProfilePairing n S.prefixAggregate (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0) -
      logTotalValuation n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1)) := by
  have hc : ∀ k m μ, ((shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ : ℝ≥0) : ℝ) =
      stepIndicatorSum g (fun i => ((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity) μ := fun k m μ => by
    unfold shiftedStepBoxProfile stepIndicatorSum
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.coe_toNNReal _ (by unfold truncatedStepWeight
                                bound [g.base_scale_pos])]
    rfl
  have hp : ∀ m μ, ((S.prefixAggregate m μ : ℝ≥0) : ℝ) = stepIndicatorSum g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := fun m μ => by
    unfold StepBoxUnion.prefixAggregate stepIndicatorSum
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    aesop
  simp only [logProfilePairing, logTotalValuation, hc, hp, stepIndicatorSum_mul, setIntegral_stepIndicatorSum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold StepBoxUnion.valuationFiltrationPairingSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← stepBoxCoeff_mul_phi_mul_f S hi hs P i, ← sum_triangular_step_diff_eq (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]
                 simp), Finset.mul_sum, Finset.mul_sum]
  field_simp

end StepBoxIntegral

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} (S : DigitFiltrationSynthesis.FiltrationMatrixInput D)

/-- Constructs the prime-power digit filtration obtained by shearing coordinate i by an integer multiple of coordinate j. -/
def shearedDigitFiltration (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.assembleDigitBox S n b fun ω α => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω

/-- Extends an integer-indexed filtration family to the projective line over ZMod p by sending infinity to zero. -/
def extendFamilyToOnePoint (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

/-- Computes the Fano-based error term in the prime-fiber projective convolution estimate. -/
def projectiveFanoErrorTerm (exclSet T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * exclSet ^ 2 * T ^ 4 * (1 + k ^ 2 * fanoBound (8 * card * τ) (3 * T ^ 2))

namespace ProfileShiftEnergy

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem profileShift_bounds_and_mul_gap (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.uniformDigitTransfer k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.uniformDigitTransfer k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.uniformDigitTransfer k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by simp_all
  by_cases h : a m μ = c m μ
  · simpa [Cone.uniformDigitTransfer, h] using div_nonneg (hlo.le.trans hlh) hk'.le
  obtain ⟨⟨h1, h2⟩, _, -⟩ := profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))
  rw [show (Cone.uniformDigitTransfer k a c m μ : ℝ) = μ / k by
    simp [Cone.uniformDigitTransfer, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ (hlo.trans_le h1).le]]
  exact ⟨by linarith [div_le_div_of_nonneg_right (by linarith : μ ≤ 2 * μ) hk'.le], div_le_div_of_nonneg_right h2 hk'.le, rfl⟩

/-- Shows that shifting an interlaced digit-profile pair by the balanced step preserves bounded decreasing profiles. -/
theorem isBoundedDecreasing_profileShift_pair (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    IsBoundedDecreasingDigitProfile n (a - Cone.uniformDigitTransfer k a c) ∧ IsBoundedDecreasingDigitProfile n (c + Cone.uniformDigitTransfer k a c) := by
  have htc := fun m μ => by
    exact_mod_cast (profileShift_bounds_and_mul_gap hk hlo hlh profile_gap_bounds m μ).1
  have hT : ∀ m, Measurable (Cone.uniformDigitTransfer k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const (measurable_real_toNNReal.div_const _)
  have hV : ∀ m, n ≤ m → Cone.uniformDigitTransfer k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.uniformDigitTransfer, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  exact ⟨⟨fun m => (ha.1 m).sub (hT m), ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
      fun m μ => tsub_le_self.trans ((hac m μ).2.trans (le_tsub_of_add_le_left (htc m μ))),
      fun m hm => by simp [ha.2.2.2 m hm]⟩,
    ⟨fun m => (hc.1 m).add (hT m), ⟨B, fun m μ => (add_comm _ _).trans_le ((htc m μ).trans (hB m μ))⟩,
      fun m μ => ((add_comm _ _).trans_le (htc (m + 1) μ)).trans ((hac m μ).2.trans le_self_add),
      fun m hm => by simp [hc.2.2.2 m hm, hV m hm]⟩⟩

open Cone.FourierProfileStability DigitFiltrationSynthesis in
theorem shift_energy_le_of_mismatch (hW : HasExplicitDigitIntervalCriteria) (hk : 0 < k) (hlo : 0 < lo) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.limitTowerPairing p n a a + Cone.limitTowerPairing p n c c - 2 / k * restrictedProfileDiffSum p n a c ≤
      Cone.limitTowerPairing p n (a - Cone.uniformDigitTransfer k a c) (a - Cone.uniformDigitTransfer k a c) +
        Cone.limitTowerPairing p n (c + Cone.uniformDigitTransfer k a c) (c + Cone.uniformDigitTransfer k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have key := profileShift_bounds_and_mul_gap (hi := max lo hi) hk hlo (le_max_left _ _) fun m μ h =>
    let ⟨⟨h1, h2⟩, h3⟩ := profile_gap_bounds m μ h; ⟨⟨h1, h2.trans (le_max_right _ _)⟩, h3⟩
  have hT : ∀ m, Measurable (Cone.uniformDigitTransfer k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const (measurable_real_toNNReal.div_const _)
  unfold Cone.limitTowerPairing restrictedProfileDiffSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have htc := fun μ => by exact_mod_cast (key m μ).1
  have hsq : ∀ φ : ℝ → ℝ≥0, Measurable φ → (∀ μ, φ μ ≤ B) →
      IntegrableOn (fun μ => (φ μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := fun φ hφ h =>
    integrable_weighted_tail_of_eventually_le (hφ.coe_nnreal_real.pow_const 2) (B * B) fun μ _ => by
      have := NNReal.coe_le_coe.2 (h μ)
      rw [abs_of_nonneg (by positivity)]
      nlinarith
  have I1 := hsq _ (ha.1 m) (hB m)
  have I2 := hsq _ (hc.1 m) fun μ => (hac m μ).1.trans (hB m μ)
  have I3 : IntegrableOn (fun μ => (Cone.uniformDigitTransfer k a c m μ : ℝ) * (a m μ - c m μ)) (openDigitInterval p) (logDigitMeasure p) :=
    integrable_weighted_tail_of_eventually_le ((hT m).coe_nnreal_real.mul ((ha.1 m).coe_nnreal_real.sub (hc.1 m).coe_nnreal_real)) (B * B) fun μ _ => by
      have := (key m μ).1
      have := NNReal.coe_le_coe.2 (hB m μ)
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have I4 : IntegrableOn (fun μ => ((a m μ - Cone.uniformDigitTransfer k a c m μ : ℝ≥0) : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) :=
    hsq _ ((ha.1 m).sub (hT m)) fun μ => tsub_le_self.trans (hB m μ)
  have I5 : IntegrableOn (fun μ => ((c m μ + Cone.uniformDigitTransfer k a c m μ : ℝ≥0) : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) :=
    hsq _ ((hc.1 m).add (hT m)) fun μ => (add_comm _ _).trans_le ((htc μ).trans (hB m μ))
  have I12 : IntegrableOn (fun μ => (a m μ : ℝ) ^ 2 + (c m μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := I1.add I2
  have e : 2 / k * ∫ μ in openDigitInterval p, ((a m μ : ℝ) - c m μ) =
      ∫ μ in openDigitInterval p, 2 * ((Cone.uniformDigitTransfer k a c m μ : ℝ) * (a m μ - c m μ)) ∂logDigitMeasure p := by
    rw [← integral_const_mul, hW.1 p, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      DigitWeightTrim.integral_logDigitMeasure_eq_Ico, ← integral_indicator measurableSet_Ico]
    congr 1
    funext μ
    by_cases h : μ ∈ Set.Ioo (1 : ℝ) p
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (Set.Ioo_subset_Ico_self h)]
      grind
    · rw [Set.indicator_of_notMem h, Set.indicator_apply]
      simp_all
  simp only [restricted_self_pairing_eq_integral_sq, e, Pi.sub_apply, Pi.add_apply]
  rw [← integral_add I1 I2, ← integral_sub I12 (I3.const_mul 2), ← integral_add I4 I5]
  refine setIntegral_mono (I12.sub (I3.const_mul 2)) (I4.add I5) fun μ => ?_
  rw [NNReal.coe_sub ((self_le_add_right _ _).trans (htc μ)), NNReal.coe_add]
  nlinarith

theorem profile_dist_sq_le_of_pointwise_bound {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.submoduleDimensionGap p n f g ≤ n * (C ^ 2 * Real.log p) := by
  apply (Cone.FourierProfileStability.profile_dist_sq_le_of_pointwise_bound (k := C / 2) one_pos le_rfl fun m μ _ => by simp_all).trans_eq
  rw [ProjectiveNodeScores.log_digit_measure_real_univ]
  ring

end ProfileShiftEnergy

theorem restrictToDigitInterval_eq_self_of_support (hW : HasExplicitDigitIntervalCriteria) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictToDigitInterval p γ = γ :=
  restrictToDigitInterval_eq_self hW le_rfl hs

theorem integral_logDigitMeasure_eq_setIntegral {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂DigitFiltrations.logDigitMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ :=
  DigitWeightTrim.integral_logDigitMeasure_eq_Ico g

theorem setIntegral_Ico_inv_mul_eq_Ioi_div {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from one_pos.trans hμ.1), div_eq_inv_mul]
  · simp [Set.indicator, hf μ hμ, ite_self]

/-- Identifies the prime-local quadratic and linear profile integrals with their global counterparts under support bounds. -/
theorem localProfileNorms_eq_globalProfileNorms (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumConeSelfPairing p n b = sumLogSelfPairing n b ∧ sumConeTotalValuation p n b = sumLogTotalValuation n b :=
  ⟨Finset.sum_congr rfl fun α _ => coneDigitPairing_eq_logProfilePairing hW le_rfl (hs α) (hs α),
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
      rw [restrictToDigitInterval_eq_self hW le_rfl (hs α m)]
      exact integral_logDigitMeasure_eq_div fun μ h => hs α m μ (by simp_all)⟩

theorem localGapIntegral_eq_globalGapIntegral (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hasValuationTableEntry_of_over : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictedProfileDiffSum p n a c = profileDiffIntegralSum n a c :=
  Finset.sum_congr rfl fun m _ => by
    rw [hW.1 p]
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      (fun μ h => one_pos.trans h.1) fun μ h => ?_).symm
    grind

/-- Verifies boundedness, monotonicity, and support bounds for a nonnegatively rescaled digit-profile family. -/
theorem scaled_profile_family_bounds {g : IsScaledIntegral} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (hDeterminedOnWitnessBlock : ∀ α, g.IsLogGridStepProfile (a α)) (hFirstConstraint : ∀ α m μ, a α m μ ≤ 1) {MatchesOrbitActivity suppCut : ℝ} (hWitnessEstimate : 0 ≤ MatchesOrbitActivity)
    (hOneLeScale : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < suppCut) :
    (∀ α, IsBoundedDecreasingDigitProfile n ((MatchesOrbitActivity.toNNReal • a) α)) ∧ (∀ α m μ, ((MatchesOrbitActivity.toNNReal • a) α m μ : ℝ) ≤ MatchesOrbitActivity) ∧
      ∀ α m μ, (MatchesOrbitActivity.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < suppCut := by
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ hSideCondition => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, hVanishing⟩ := ha α
    exact ⟨fun m => (hmeas m).const_mul _, ⟨_, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) zero_le⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hanti m μ) zero_le, fun m hm => by simp_all⟩
  · exact (NNReal.coe_le_coe.2 (mul_le_of_le_one_right zero_le (hFirstConstraint α m μ))).trans (Real.coe_toNNReal _ hWitnessEstimate).le
  · obtain ⟨i, hi, hμ1, hμ2⟩ : ∃ i < g.K, μ ∈ g.encodedInput i := by
      by_contra h
      push Not at h
      exact hSideCondition (by simp [(hDeterminedOnWitnessBlock α).2 m μ h])
    have hη := g.log_step_pos
    exact ⟨by linarith [le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (by positivity : (0 : ℝ) ≤ i * g.η))],
      by linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hi : (i : ℝ) + 1 ≤ g.K) hη.le)) g.base_scale_pos.le]⟩

/-- Transfers interlacing and gap lower bounds to a positively rescaled pair of digit profiles. -/
theorem scaled_profile_interlacing_and_gap {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T MatchesOrbitActivity lo hi exclSet : ℝ} {k : ℕ}
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (hHiLeMax : hi ≤ exclSet) (hk : 0 < k) (hCastUpper : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (profile_gap_bounds : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ MatchesOrbitActivity * ((a i m μ : ℝ) - a j m μ) ∧
      MatchesOrbitActivity * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (MatchesOrbitActivity.toNNReal • a) j m μ ≤ (MatchesOrbitActivity.toNNReal • a) i m μ ∧
      (MatchesOrbitActivity.toNNReal • a) i (m + 1) μ ≤ (MatchesOrbitActivity.toNNReal • a) j m μ) ∧
    (∀ m μ, ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ∧
        ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / k ≤ ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ∧
        ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≤ μ) := by
  refine ⟨fun m μ => ⟨mul_le_mul_of_nonneg_left (hint m μ).1 zero_le, mul_le_mul_of_nonneg_left (hint m μ).2 zero_le⟩,
    fun m μ h => ?_, fun m μ h => ?_⟩
  all_goals
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hWitnessEstimate.le, ← mul_sub] at h ⊢
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := profile_gap_bounds m μ (right_ne_zero_of_mul h)
    have := (div_le_div_of_nonneg_right (by linarith : 2 * μ ≤ 2 * hi) (Nat.cast_nonneg k)).trans (hCastUpper.trans h1)
    first | exact ⟨⟨hlo, hhi⟩, this, h2⟩ | grind

namespace FourierKernelPairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {σ₁ : Type} [Fintype σ₁] [DecidableEq σ₁]

theorem radialNorm_fourierKernel_eq_lift {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : radialNorm (realPlaceFourierKernel p N z r) = radialNorm (Cone.primePointComplexFourierKernel N z) := by
  unfold realPlaceFourierKernel Cone.primePointComplexFourierKernel
  rw [norm_projective_support_eq_section_norm p _ _ (primePointEmbedding p r)]

open Classical in
/-- Adds the squared entropy of an independent uniform variable when adjoining it to an inserted projective node. -/
theorem radialNorm_sq_lift_insert_indep_pair {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ} {Z₀ : DigitSampleSpace → Θ}
    (hT : Loc T) (hEventualFamilyBound : IsLocallyUniform R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, IsFixedOverVariable Z₀ (z v))
    (hTransportedInputIndependent : IsDeterminedBy T Z₀) (t : ℝ≥0) :
    radialNorm (Cone.primePointComplexFourierKernel (insert w N) (Function.update z w (t • kernelPartitionFiltration W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      radialNorm (Cone.primePointComplexFourierKernel (insert w N) (Function.update z w (t • kernelPartitionFiltration W (commonRefinement T R)))) ^ 2 := by
  rw [← radialNorm_fourierKernel_eq_lift _ _ w, ← radialNorm_fourierKernel_eq_lift _ _ w]
  unfold realPlaceFourierKernel
  have node_prime_approx : ∀ u : W.M.F, ∀ v ∈ insert (primePointEmbedding (K := PrimeFieldClosure p) p w) (N.map (primePointEmbedding p)),
      Function.update z w u (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) =
        Function.update (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointEmbedding p w) u v := by
    intro u v statusFlagWeight
    rcases Finset.mem_insert.1 statusFlagWeight with rfl | statusFlagWeight
    · simp
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 statusFlagWeight
      have hSideCondition : v' ≠ w := by aesop
      simp_all
  rw [Finset.map_insert, projective_conv_congr_nodes p _ _ _ _ (node_prime_approx _), projective_conv_congr_nodes p _ _ _ _ (node_prime_approx _), ← (radialNorm_sq_projConv_insert_indep p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))
    (by rwa [Finset.mem_map']) hT hEventualFamilyBound hi (fun v hv => by
      aesop)
    hTransportedInputIndependent t (primePointEmbedding p w))]
  rw [(partition_joint_eq_box_of_indep (W := W) hTR).1, smul_box_distrib]

omit [W.IsDense] in
theorem fixed_by_stabilizer_mono {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') {y : W.M.F} (hy : IsFixedOverVariable Z y) :
    IsFixedOverVariable Z' y :=
  fun g hg => hy g (funext fun ω => h _ _ (congrFun hg ω))

/-- Replaces coordinate c of a vector-valued random variable by zero and pairs it with an auxiliary variable. -/
def zeroedCoordWithAux {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) : DigitSampleSpace → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_coord_zeroedRest {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : DigitSampleSpace → σ₁ → G} {Z₁ : DigitSampleSpace → Θ}
    (h : IsLocallyUniform (commonRefinement e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c) := by
  classical
  refine (locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv h (((Equiv.funSplitAt c G).prodCongr (Equiv.refl Θ)).trans (Equiv.prodAssoc _ _ _)))).2.2.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' hω => ?_
  simp at hω
  simp [zeroedCoordWithAux]
  refine ⟨funext fun b' => ?_, hω.2⟩
  by_cases hb : b' = c
  · simp_all
  · simp [hb]
    exact congrFun hω.1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem coord_zeroedRest_factors_iff {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) :
    IsDeterminedBy (commonRefinement (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c)) (commonRefinement e Z₁) ∧
      IsDeterminedBy (commonRefinement e Z₁) (commonRefinement (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c)) := by
  classical
  refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;> simp only [zeroedCoordWithAux, Prod.mk.injEq] at hω ⊢
  · simp_all
  · refine ⟨funext fun b' => ?_, hω.2.2⟩
    by_cases hb : b' = c
    · simp_all
    · simpa [hb] using congrFun hω.2.1 b'

end FourierKernelPairing

theorem ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice (w : ShuktaAnalyticData) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h) n a fun ω α => E α ω) := by
  simp [ShuktaAnalyticData.assembleDigitBox, ShuktaAnalyticData.specialFiberDigitFiltration, h, Cone.assembleDigitBox, level_slice_finset_box_sum]

/-- Shows that reindexing coordinates by an equivalence leaves the multi-coordinate digit filtration unchanged. -/
theorem Cone.multi_filtration_reindex_equiv {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {F : DigitSampleSpace → κ → ZMod (p ^ n)} (hF : IsLocallyUniform F) :
    Cone.assembleDigitBox S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.assembleDigitBox S n a F := by
  have hU := (locally_uniform_pi_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, hCone, hmem, -⟩ := exists_flat_cone_of_indep_family hU.2 (x := fun k => assemblePrimePowerDigitFiltration S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.prime_power_digit_replication_family S (ha k)).replication_bound _ (hU.1 k), (Cone.prime_power_digit_replication_family S (ha k)).eqv.idempotent_fixes_image (hU.1 k)⟩
  have h := hCone.finset_box_map_embedding e.toEmbedding (t := Finset.univ) (u := fun k => assemblePrimePowerDigitFiltration S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  simp_all [assembleDigitBox]

open Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrationSynthesis ShuktaAnalysis.Cone
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem entropy_pi_le_sum (F : DigitSampleSpace → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : DigitSampleSpace => () := ⟨∅, fun _ _ _ => rfl⟩
      simpa [digit_prob_eq_zero_of_false (A := fun _ => False) fun _ => id] using
        (entropy_le_of_fiber_imp (Z' := fun ω (x : (∅ : Finset σ)) => F ω x) hc fun ω ω' _ =>
          funext fun x => absurd x.2 (Finset.notMem_empty _)).trans (entropy_le_of_prob_ne_constant hc ())
    | insert a s ha ih =>
      have hs := Loc.indexedSubspaceProduct fun x : s => hF x
      rw [Finset.sum_insert ha]
      refine (entropy_le_of_fiber_imp ((hF a).commonRefinement hs) fun ω ω' h => funext fun ⟨x, hx⟩ => ?_).trans
        ((entropy_pair_le_add (hF a) hs).trans (by linarith))
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · simp_all
      · exact congrFun (congrArg Prod.snd h) ⟨x, hx'⟩
  exact (entropy_le_of_fiber_imp (Loc.indexedSubspaceProduct fun x : (Finset.univ : Finset σ) => hF x)
    fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩).trans (key _)

theorem uniform_sheared_coords {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) (s : ZMod m) : IsLocallyUniform fun ω α => shearResidueTuple E i j s α ω := by
  convert locally_uniform_comp_equiv hE
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => funext fun α => by grind
      right_inv := fun x => funext fun α => by grind } using 1
  funext ω α
  by_cases h : α = i <;> simp [shearResidueTuple, h, Function.update_apply, hij.symm]

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Bounds the distance between two sheared digit filtrations via the Fano binary-entropy error bound. -/
theorem dist_shearedDigitFiltration_le_fano {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) {ϱ : ℝ≥0}
    (hShiftNonneg : ∀ α, ∀ μ ∈ openDigitInterval p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α => E α ω) (hCombinedModel : IsLocallyUniform fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, uniformEventProb (fun ω => shearResidueTuple E i j s α ω ≠ shearResidueTuple E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (shearedDigitFiltration S n b E i j s) (shearedDigitFiltration S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * fanoBound ε (n * Real.log p)) := by
  let s' := (s : ZMod (p ^ n))
  have h₁ := uniform_sheared_coords hij hE s'
  have h₂ := uniform_sheared_coords hij hCombinedModel s'
  refine (dist_digit_box_le_sqrt_entropy S hb hShiftNonneg h₁ h₂).trans ?_
  gcongr
  rw [fanoBound, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => shearResidueTuple E i j s' α ω -
      shearResidueTuple E'' i j s' α ω := fun α =>
    (h₁.1.commonRefinement h₂.1).comp fun x => x.1 α - x.2 α
  refine (entropy_pi_le_sum _ hloc).trans ((Finset.sum_le_sum (g := fun _ => Real.binEntropy ε + ε * (n * Real.log p))
    fun α _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have hq : uniformEventProb (fun ω => shearResidueTuple E i j s' α ω -
      shearResidueTuple E'' i j s' α ω ≠ 0) ≤ ε := by
    simpa only [ne_eq, sub_eq_zero] using h s' α
  refine (entropy_le_of_prob_ne_constant (hloc α) 0).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  gcongr
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by unfold uniformEventProb
                                                    simp, by linarith⟩ ⟨hε, by linarith⟩ hq

/-- Bounds the difference of squared radial norms of two Fourier kernels by pairwise distances and norm sums. -/
theorem fourierKernel_norm_sq_sub_le {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N z r) ^ 2 - radialNorm (realPlaceFourierKernel p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (radialNorm (z v) + radialNorm (z' v)) := by
  have hn : ∀ y : OnePoint (ZMod p) → M.F, radialNorm (realPlaceFourierKernel p N y r) ≤ ∑ v ∈ N, radialNorm (y v) := fun y => by
    have h := ProjectiveDigit.dist_fiber_le_sum_dist N r (z := y) (z' := fun _ => 0)
    rwa [ProjectiveDigit.fiber_zero_family] at h
  have h0 : 0 ≤ radialNorm (realPlaceFourierKernel p N z' r) := dist_nonneg
  have h1 : 0 ≤ radialNorm (realPlaceFourierKernel p N z r) := dist_nonneg
  have h2 : radialNorm (realPlaceFourierKernel p N z r) - radialNorm (realPlaceFourierKernel p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (realPlaceFourierKernel p N z r) (realPlaceFourierKernel p N z' r) 0
    unfold radialNorm
    linarith [ProjectiveDigit.dist_fiber_le_sum_dist N r (z := z) (z' := z')]
  rw [Finset.sum_add_distrib]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hn z) (hn z'))
    (Finset.sum_nonneg fun _ _ => dist_nonneg : 0 ≤ ∑ v ∈ N, dist (z v) (z' v))]

open Shukta.MetricCone

theorem digit_family_reduction_compat {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  ScalarCarryProb.uniformEventProb_mono_of_imp h

namespace BinEntropyHelpers

/-- Upper-bounds the binary entropy of x in [0, 1) by 2 * sqrt(x) + x. -/
theorem binEntropy_le_two_sqrt_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · aesop
  have hr0 := Real.sqrt_pos.2 hx
  have h1x : 0 < 1 - x := by linarith
  have hA := Real.one_sub_inv_le_log_of_pos hr0
  rw [Real.log_sqrt h0] at hA
  have e : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
    grind
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1x) h1x.le, mul_inv_cancel₀ h1x.ne']

end BinEntropyHelpers

/-- The scale data imply a digit base of at least seven, its logarithm at least one, and the digit length bounded by the scale. -/
theorem DigitApproximationScales.digit_base_log_and_length_bounds (sc : DigitApproximationScales) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.prime_weights_sum_one]
                                                       simp)
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) (sc.has_bounded_filtration_support P hP).2
  have hl : 1 ≤ Real.log sc.Y := by rw [Real.le_log_iff_exp_le (by linarith)]
                                    linarith [Real.exp_one_lt_d9]
  exact ⟨h7, hl, by nlinarith [sc.depth_mul_log_endpoint_le]⟩

theorem sum_prime_filter_Iic_eq_Ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := rfl

end ShuktaAnalysis
end
end
section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.DigitProfileExtraction

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem normalized_step_kernel_finite (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : (normalizedStepFourierKernel S n N U m E₁ E₂).HasFiniteFiltrationDegree :=
  (prime_point_complex_kernel_properties N _).fin.smul _

/-- The normalized complex step kernel evaluates at an embedded prime point to the split-profile assembly with reciprocal-cardinality split. -/
theorem normalized_step_kernel_eval_prime_point (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) s :
    (normalizedStepFourierKernel S n N U m E₁ E₂).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s) =
      projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := open CompletedFamilyFiltration FractionalStepPairings in by
  rw [normalizedStepFourierKernel, evaluation_fiber_smul_of_ne_zero,
    complex_step_kernel_eval_split S hW hU hUI hm hk hE, smul_smul,
    inv_projective_card_mul_card hk, one_smul]

/-- The squared norm of the normalized step kernel is the set-weight self-pairing times the explicit split-step coefficient. -/
theorem normalized_step_kernel_norm_sq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    radialNorm (normalizedStepFourierKernel S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := open CompletedFamilyFiltration FractionalStepPairings in by
  rw [← norm_completed_filtration_eval _ $ primePointEmbedding p OnePoint.infty,
    normalized_step_kernel_eval_prime_point S hW hU hUI hm hk hE, inv_card_split_assembly_norm_sq S hU hUI hm hk hE]

/-- The normalized step kernel's pairing with a constant lift dominates the mean of the corresponding pairings with the projective steps. -/
theorem mean_step_pairing_le_kernel_pairing (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) r :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing r (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) ≤ conePairing (CompletedFamilyFiltration.constantLift _ r) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  rw [normalizedStepFourierKernel, cone_pairing_smul_right,
    Finset.sum_congr rfl $ fun _ _ ↦ cone_pairing_comm r _]
  push_cast
  gcongr
  exact sum_pairing_le_complex_kernel_lift N _ r

/-- The defect of the normalized step kernel is bounded by the set-weight self-pairing times one minus twice the reciprocal node count. -/
theorem normalized_step_kernel_defect_le (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : (normalizedStepFourierKernel S n N U m E₁ E₂).degreeDefect ≤ (1 - 2 * (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := open CompletedFamilyFiltration FractionalStepPairings in by
  have hq : (N.card : ℝ) ≠ 0 := by
    positivity
  have h := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ step_kernel_slope_pairing_at_point S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [normalizedStepFourierKernel, CompletedFamilyFiltration.degreeDefect, extended_filtration_degree_smul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ← CompletedFamilyFiltration.degreeDefect, complex_step_kernel_defect_eq_sum,
    complex_step_kernel_norm_sq S hW hU hUI hm hk hE]
  push_cast
  grw [h]
  apply le_of_eq
  grind

open Finset in
/-- A weighted sum of step slope pairings has an explicit lower bound with a loss controlled by the reciprocal node count. -/
theorem weighted_step_slope_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) - (1 - 2 * (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ≤
      ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (θ v • projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (normalizedStepFourierKernel S n N U m E₁ E₂) - (normalizedStepFourierKernel S n N U m E₁ E₂).degreeDefect := open CompletedFamilyFiltration FractionalStepPairings in by
  have hq : (N.card : ℝ) ≠ 0 := by
    positivity
  simp only [normalizedStepFourierKernel, completed_filtration_pairing_smul, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sum]
  rw [CompletedFamilyFiltration.degreeDefect, extended_filtration_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← CompletedFamilyFiltration.degreeDefect, complex_step_kernel_defect_eq_sum, complex_step_kernel_norm_sq S hW hU hUI hm hk hE]
  push_cast
  let z v := projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U))
    (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v
  let K := primePointComplexFourierKernel N z
  have hs := sum_le_sum fun v hv ↦ by
    have hb := step_kernel_slope_pairing_at_point S hW hU hUI hm hk hE v
    have ht : (θ v : ℝ) ≤ 1 := mod_cast hθ v hv
    have hc := slope_pairing_has_pairing_properties K (primePointEmbedding p v) 0 (z v) (θ v) ⟨(θ v).2, ht⟩
    simp [completed_filtration_pairing_zero,
      ConeCalculus.geodesic_interpolate_zero_left _ (hθ v hv)] at hc
    exact (add_le_add_left (mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr ht))
      (asymptoticJetPairing (primePointEmbedding p v) (z v) K)).trans (by simpa [sub_mul, z, K] using hc)
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one] at hs
  linear_combination (norm := field_simp) (N.card : ℝ)⁻¹ * hs
  linarith

open Finset Function Nat in
/-- The Fourier profile assembly paired with a split step is bounded by the corresponding aggregate slope pairing under the normalized gap and independence conditions. -/
theorem fourier_profile_pairing_le_kernel_slope (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < scaledDiagonalScore N (a - c) m μ) {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) s :
    conePairing (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s)
             (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ projectiveDigitPair S n (a (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))
        (c (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          y (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (normalizedStepFourierKernel S n N U m E₁ E₂) := open CompletedFamilyFiltration FractionalStepPairings in by
  classical
  simp only [divisorDegree, sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
  let w := restrictedIdentityWeight U
  let k := digitWeightPairing p w w
  let T (f : ℕ → _) i := digitWeightPairing p (restrictToDigitInterval p (f i)) w
  let F f := ∑ i ∈ range m, T f i
  let d := (N.card : ℝ)⁻¹
  let P f g := projectiveDigitPair S n f g E₁ E₂
  let K := normalizedStepFourierKernel S n N U m E₁ E₂
  let e := primePointEmbedding (K := PrimeFieldClosure p) p
  let J v x := asymptoticJetPairing (e v) x K
  let t v := min (ω v) 1
  let u := buildLocalModel (m + 1) w
  let l := buildLocalModel m w
  have su := step_succ_set_weight_cutoff_coeff (U := U) m
  have sl := step_set_weight_cutoff_coeff (U := U) m
  have bu := bounded_decreasing_of_cutoff_coeffs hU hUI hm 1 le_rfl su
  have bl := bounded_decreasing_of_cutoff_coeffs hU hUI hm 0 zero_le sl
  have hlu i μ (_ : μ ∈ openDigitInterval p) := cutoff_profile_le_of_coeff_le sl su le_rfl zero_le i μ
  have mean := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE
  have hq : (N.card : ℝ) ≠ 0 := by
    positivity
  have cut f (q : ℝ≥0) {g} (h : _) : limitTowerPairing p n f g = F f + q * T f m :=
    profile_pairing_fractional_cutoff_eq hUI hm f q h
  have hs := sum_le_sum fun v hv ↦ show J v (t v • P u l v) +
      F (a v) + F (c v) - 2 * m * t v * k +
      d * (T (a v) m - t v * k) + (1 - d) * T (c v) m ≤ J v (P (a v) (c v) v ⊞₂ y v) from by
    obtain ⟨ha', hc', hca, has, hcs⟩ := extract_step_from_profile_pair hU hUI hm (ha v) (hc v) (hac v) (hω v hv)
    set a' := a v - t v • u
    set c' := c v - t v • l
    have ht : t v ≤ 1 := min_le_right _ _
    have hx := projective_digit_pair_add S (bounded_decreasing_scaled_set_step hU hUI hm ht) ha'
      (bounded_decreasing_scaled_set_step hU hUI hm.le ht) hc' hE v
    rw [has, hcs, projective_assembly_scale_both S bu bl (t v) hE] at hx
    have hy0 : 0 ≤ conePairing (constantLift _ (y v)) K := by
      have h := mean (y v)
      rwa [sum_eq_zero (fun j _ ↦ ?_), mul_zero] at h
      have hfix := projective_assembly_replication_and_fix S bu bl hE j
      rw [cone_pairing_comm]
      exact pairing_eq_zero_of_indep integerNodeProjectiveConv hfix.1 hfix.2 (hy v hv)
    have peel {f g j} (bg : IsBoundedDecreasingDigitProfile n g)
        (hfg : t v • buildLocalModel j w + g = f) i :
        T f i = T g i + ↑(if i < j then t v else 0) * k := by
      obtain ⟨B, hB⟩ := bg.2.1
      exact pairing_restrict_of_set_weight_add hU hUI (bg.1 i) ⟨B, hB i⟩ _ $ by
        rw [← hfg]
        split_ifs <;> simp [buildLocalModel, w, *]
    have peelSum {f g j} (bg : IsBoundedDecreasingDigitProfile n g)
        (hfg : t v • buildLocalModel j w + g = f) (hj : m ≤ j) :
        F f = F g + m * (t v * k) := by
      unfold F
      rw [sum_congr rfl (fun i hi ↦ (peel bg hfg i).trans (by rw [ite_eq_left ((mem_range.mp hi).trans_le hj)])),
        sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have hmean := mean (P a' c' v)
    rw [← add_sum_erase _ _ hv,
      pairing_projective_digit_pair_same S ha' bu hc' bl hca hlu hE v,
      sum_congr rfl (fun j hj ↦ pairing_projective_digit_pair_cross S ha' bu hc' bl hca hlu hE
        (ne_of_mem_erase hj).symm),
      sum_const, nsmul_eq_mul, card_erase_of_mem hv,
      cast_sub (by omega), cast_one] at hmean
    simp [cut _ 1 su, cut _ 0 sl] at hmean
    simp [peelSum ha' has (le_succ _), peelSum hc' hcs le_rfl,
      peel (g := a') ha' has m, peel (g := c') hc' hcs m]
    have h1 := slope_pairing_add_le_box K (e v) (P (a v) (c v) v) (y v)
    have h2 := slope_pairing_add_le_box K (e v) (t v • P u l v) (P a' c' v)
    rw [← hx] at h2
    dsimp only [J, P, d] at hmean h1 h2 hy0 ⊢
    linear_combination (norm := field_simp) hmean + h1 + h2 + hy0
    linarith
  have hi := inv_projective_card_le_one hk
  have us := upper_split_profile_cutoff_coeff (U := U) m (↑N.card)⁻¹
  have ls := lower_split_profile_cutoff_coeff (U := U) m (↑N.card)⁻¹
  rw [pairing_projective_digit_pair_same S (upper_fourier_profile_bounded_decreasing hW ha hc hac)
    (bounded_decreasing_of_cutoff_coeffs hU hUI hm _ tsub_le_self us)
    (lower_fourier_profile_bounded_decreasing hW ha hc hac)
    (bounded_decreasing_of_cutoff_coeffs hU hUI hm _ hi ls)
    (fun i μ hμ ↦ (fourier_profiles_interleave hW ha hc hac i μ hμ).1)
    (fun i μ _ ↦ cutoff_profile_le_of_coeff_le ls us le_rfl (inv_card_le_complement_of_three_le hk) i μ)
    hE s, cut _ _ us, cut _ _ ls, NNReal.coe_sub hi]
  push_cast
  simp [sum_add_distrib, ← mul_sum, ← sum_mul] at hs
  have bands := fourier_profiles_pairing_add_eq_sum (N := N) hW hU hUI ha hc hac
  have hf := sum_congr (s₁ := range m) rfl fun i _ ↦ bands i
  rw [sum_comm] at hf
  have hm' := bands m
  simp [sum_add_distrib] at hf hm'
  linear_combination hs + hf + (1 / 2) * hm' +
    (1 / 2 - d) * fourier_gap_pairing_eq_clipped_sum hU hUI ha hc hac ω hω hg +
    weighted_step_slope_sum_lower_bound S hW hU hUI hm hk hE t (fun _ _ ↦ min_le_right _ _)

end ShuktaAnalysis.Cone
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProfileStepRemoval
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem set_digit_weight_le_prime (hW : HasExplicitDigitIntervalCriteria) {U} (hUI : U ⊆ openDigitInterval p) μ : restrictedIdentityWeight U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
    simpa using (hUI hμ).2.le
  simp_all [restrictedIdentityWeight]

theorem set_step_profile_of_digit_criteria (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j}
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) := by
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold buildLocalModel
    split_ifs
    · exact measurable_real_toNNReal.indicator hU
    fun_prop
  · unfold buildLocalModel
    split_ifs
    · exact set_digit_weight_le_prime hW hUI μ
    simp
  · unfold buildLocalModel
    bound
  grind [buildLocalModel]

theorem upper_profile_sub_succ_step_decreasing (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (ha : IsBoundedDecreasingDigitProfile n a) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    IsBoundedDecreasingDigitProfile n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i ↦ (ha.1 i).sub (measurable_const.mul ((set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)).1 i)), ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩,
    fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [buildLocalModel]
    by_cases hμ : μ ∈ U
    · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have hIntegralImaginaryPart : i = m := by omega
          subst hIntegralImaginaryPart
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (hScaledDigitWeightLeGap μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp 
          grind
    · have hg : restrictedIdentityWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

theorem lower_profile_sub_step_decreasing (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    IsBoundedDecreasingDigitProfile n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) := by
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i ↦ (hc.1 i).sub (measurable_const.mul ((set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)).1 i)), ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩,
    fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [buildLocalModel]
    by_cases hμ : μ ∈ U
    · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have hIntegralImaginaryPart : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [hIntegralImaginaryPart] at h4
          have h5 :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (hScaledDigitWeightLeGap μ hμ))
          rw [hIntegralImaginaryPart]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp 
          grind
    · have hg : restrictedIdentityWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

open Set in
theorem restrict_scaled_set_weight_eq_self {U} (hUI : U ⊆ openDigitInterval p) (t : ℝ≥0) : restrictToDigitInterval p (t • restrictedIdentityWeight U) = t • restrictedIdentityWeight U := by
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp_all [restrictToDigitInterval]
  · have hμU := fun h ↦ hμ (hUI h)
    simp [restrictToDigitInterval, restrictedIdentityWeight, indicator_of_notMem hμU]

/-- The squared distance between scaled set weights on the digit interval is the squared coefficient difference times the original self-pairing. -/
theorem restricted_scaled_set_dist_sq {U} (hUI : U ⊆ openDigitInterval p) (t t' : ℝ≥0) :
    digitWeightDistSq p (restrictToDigitInterval p (t • restrictedIdentityWeight U)) (restrictToDigitInterval p (t' • restrictedIdentityWeight U)) = ((t : ℝ) - t') ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  rw [restrict_scaled_set_weight_eq_self hUI, restrict_scaled_set_weight_eq_self hUI]
  unfold digitWeightDistSq digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp 
  ring

theorem upper_split_dist_sq_succ_step {U} (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n) {ε} (hε : ε ≤ 1) :
    submoduleDimensionGap p n (upperSplitDigitProfile U m ε) (buildLocalModel (m + 1) (restrictedIdentityWeight U)) = (ε : ℝ) ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  unfold submoduleDimensionGap
  rw [Finset.sum_eq_single m]
  · have h1 : upperSplitDigitProfile U m ε m = (1 - ε) • restrictedIdentityWeight U := by simp [upperSplitDigitProfile]
    have h2 : buildLocalModel (m + 1) (restrictedIdentityWeight U) m = (1 : ℝ≥0) •  restrictedIdentityWeight U := by simp [buildLocalModel]
    rw [h1, h2, restricted_scaled_set_dist_sq hUI, NNReal.coe_sub hε]
    simp
  · intro i _ hi
    have h : upperSplitDigitProfile U m ε i = buildLocalModel (m + 1) (restrictedIdentityWeight U) i := by
      simp [upperSplitDigitProfile, buildLocalModel]
      grind
    simp_all [digitWeightDistSq]
  simp_all

theorem lower_split_dist_sq_step {U} (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n) ε :
    submoduleDimensionGap p n (lowerSplitDigitProfile U m ε) (buildLocalModel m (restrictedIdentityWeight U)) = (ε : ℝ) ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  unfold submoduleDimensionGap
  rw [Finset.sum_eq_single m]
  · have h1 : lowerSplitDigitProfile U m ε m = ε • restrictedIdentityWeight U := by simp [lowerSplitDigitProfile]
    have h2 : buildLocalModel m (restrictedIdentityWeight U) m = (0 : ℝ≥0) •  restrictedIdentityWeight U := by simp [buildLocalModel]
    rw [h1, h2, restricted_scaled_set_dist_sq hUI]
    simp
  · intro i _ hi
    have h : lowerSplitDigitProfile U m ε i = buildLocalModel m (restrictedIdentityWeight U) i := by
      simp [lowerSplitDigitProfile, buildLocalModel]
      simp_all
    simp_all [digitWeightDistSq]
  simp_all

theorem upper_split_profile_decreasing_of_mem (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m}
    (hm : m < n) ε : IsBoundedDecreasingDigitProfile n (upperSplitDigitProfile U m ε) := by
  have hg := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * restrictedIdentityWeight U μ ≤ restrictedIdentityWeight U μ := fun μ ↦
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold upperSplitDigitProfile
    split_ifs
    · simpa
    · exact hg.const_smul _
    fun_prop
  · unfold upperSplitDigitProfile
    split_ifs
    · exact set_digit_weight_le_prime hW hUI μ
    · exact (hle μ).trans (set_digit_weight_le_prime hW hUI μ)
    simp
  · unfold upperSplitDigitProfile
    bound
  grind [upperSplitDigitProfile]

theorem lower_split_profile_decreasing_of_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m}
    (hm : m < n) {ε} (hε : ε ≤ 1) : IsBoundedDecreasingDigitProfile n (lowerSplitDigitProfile U m ε) := by
  have hg := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * restrictedIdentityWeight U μ ≤ restrictedIdentityWeight U μ := fun μ ↦
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold lowerSplitDigitProfile
    split_ifs
    · simpa
    · exact hg.const_smul _
    fun_prop
  · unfold lowerSplitDigitProfile
    split_ifs
    · exact set_digit_weight_le_prime hW hUI μ
    · exact (hle μ).trans (set_digit_weight_le_prime hW hUI μ)
    simp
  · unfold lowerSplitDigitProfile
    bound
  grind [lowerSplitDigitProfile]

theorem restrict_is_digit_weight_of_criteria (hW : HasExplicitDigitIntervalCriteria) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    IsDigitWeight p (restrictToDigitInterval p f) := by
  refine ⟨hf.indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ openDigitInterval p
  · simp_all [restrictToDigitInterval]
  simp_all [restrictToDigitInterval]

theorem digit_pairing_right_scale_eq f g (t : ℝ≥0) : digitWeightPairing p f (t • g) = t * digitWeightPairing p f g := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp 
  ring

theorem digit_pairing_right_zero_eq f : digitWeightPairing p f 0 = 0 := by
  unfold digitWeightPairing
  simp

theorem restrict_digit_interval_zero : restrictToDigitInterval p 0 = 0 := by
  simp [restrictToDigitInterval]

theorem digit_weight_pairing_symm f g : digitWeightPairing p f g = digitWeightPairing p g f := by
  unfold digitWeightPairing
  grind

open Set in
/-- Removing scaled cutoff weights shifts the digit pairing by an explicit self-pairing correction before the cutoff. -/
theorem digit_pairing_eq_after_step_removal (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) i :
    digitWeightPairing p (restrictToDigitInterval p ((fun μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) + fun μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ))
            (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
      digitWeightPairing p (restrictToDigitInterval p ((fun μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) ⊓ fun μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ))
        (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i)) =
      digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) + digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i)) -
        (if i < m then 2 * θ * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) else 0) := by
  classical
  have hcg : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by simpa using restrict_scaled_set_weight_eq_self hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → restrictedIdentityWeight U μ = 0 := fun μ h ↦ indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → restrictedIdentityWeight U μ = μ.toNNReal := fun μ h ↦ indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k ↦ a k μ := fun μ ↦ antitone_nat_of_succ_le fun k ↦ ha.2.2.1 k μ
  have hSetIndicatorIsDigitWeight : IsDigitWeight p (restrictedIdentityWeight U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩
                                                                                                                                   exact set_digit_weight_le_prime hW hUI μ⟩⟩
  obtain ⟨profileUpperBound, hCellCircuitBounds⟩ := ha.2.1
  obtain ⟨localUpperBound, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : buildLocalModel m (restrictedIdentityWeight U) i = restrictedIdentityWeight U := by grind [buildLocalModel]
    have hb : buildLocalModel (m + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U := by grind [buildLocalModel]
    rw [he, hb, tsub_self, restrict_digit_interval_zero, digit_pairing_right_zero_eq,             add_zero, if_pos h, hcg]
    rw [digit_weight_pairing_symm _ (restrictedIdentityWeight U), digit_weight_pairing_symm _ (restrictedIdentityWeight U),    digit_weight_pairing_symm _ (restrictedIdentityWeight U)]
    have hsum : restrictToDigitInterval p (a i) + restrictToDigitInterval p (c i) =
        restrictToDigitInterval p ((fun μ ↦ a i μ - θ * restrictedIdentityWeight U μ) + fun μ ↦ c i μ - θ * restrictedIdentityWeight U μ) + (2 * θ) • restrictedIdentityWeight U := by
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrictToDigitInterval, indicator_of_mem hμ]
        have h2 : θ * restrictedIdentityWeight U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (hScaledDigitWeightLeGap μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]
            exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le (by
          grind), tsub_add_cancel_of_le h2]
      · have hμU := fun h' ↦ hμ (hUI h')
        simp [restrictToDigitInterval, indicator_of_notMem hμ, hg0 μ hμU]
    have hX : IsDigitWeight p (restrictToDigitInterval p ((fun μ ↦ a i μ - θ * restrictedIdentityWeight U μ) + fun μ ↦ c i μ - θ * restrictedIdentityWeight U μ)) :=
      restrict_is_digit_weight_of_criteria hW (((ha.1 i).sub (measurable_const.mul    hSetIndicatorIsDigitWeight.1)).add ((hc.1 i).sub (measurable_const.mul hSetIndicatorIsDigitWeight.1)))
        (B := profileUpperBound + localUpperBound) fun μ ↦ add_le_add (tsub_le_self.trans (hCellCircuitBounds i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := digit_weight_pairing_add_right (restrict_is_digit_weight_of_criteria hW (ha.1 i) (hCellCircuitBounds i)) (restrict_is_digit_weight_of_criteria hW (hc.1 i) (hBc i)) hSetIndicatorIsDigitWeight
    rw [hsum, digit_weight_pairing_add_right hX (hSetIndicatorIsDigitWeight.smul _) hSetIndicatorIsDigitWeight, digit_pairing_right_scale_eq] at e1
    push_cast at e1
    linarith
  · subst h
    have he : buildLocalModel i (restrictedIdentityWeight U) i = 0 := by simp [buildLocalModel]
    have hb : buildLocalModel (i + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U := by simp [buildLocalModel]
    rw [he, hb, tsub_zero, restrict_digit_interval_zero, digit_pairing_right_zero_eq, digit_pairing_right_zero_eq, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, restrictToDigitInterval, indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (hScaledDigitWeightLeGap μ hμU))
      simp_all
    simp_all [restrictToDigitInterval]
  · have he : buildLocalModel m (restrictedIdentityWeight U) i = 0 := by grind [buildLocalModel]
    have hb : buildLocalModel (m + 1) (restrictedIdentityWeight U) i = 0 := by grind [buildLocalModel]
    rw [he, hb, if_neg (by omega)]
    simp [restrict_digit_interval_zero, digit_pairing_right_zero_eq]

open Matrix Fin in
theorem IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') : IsLocallyUniform (commonRefinement L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine IsLocallyUniform.uniform_of_same_fibers hE fun ω ω' ↦ ?_
  constructor
  · intro h
    simp at h ⊢
    simp [windowLogLinearForm, h.1, h.2]
  · intro h
    simp only [windowLogLinearForm, Prod.mk.injEq, cons_val_zero, cons_val_one] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      simp_all
    have h2 := congrArg (fun x ↦ g⁻¹.mulVec x) hx
    simp only [mulVec_mulVec] at h2
    simp_all

open Finset in
/-- Outside the kernel's node set, the slope pairing against a scaled test bounds the corresponding scaled squared norm of the normalized step kernel. -/
theorem step_norm_sq_mul_le_off_point_slope (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v} (statusFlagWeight : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * radialNorm (normalizedStepFourierKernel S n N U m E₁ E₂) ^ 2 ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | hParameterPositive
  · simp [CompletedFamilyFiltration.completed_filtration_pairing_zero]
  set u := projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with splitTestAssemblyDef
  set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂
    (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) w) with hLineLimitFormula
  set H := complexPlaceFourierKernel p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' with comparisonObjectDef
  have hξ : normalizedStepFourierKernel S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by positivity
  have h2 : 2 ≤ (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)).card := by grind
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have h0 := div_ne_zero hIndexPos hParameterPositive
  have hct := div_support_inner_le_off_point_pairing p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' h2 (by
    rw [mem_map' ]
    exact statusFlagWeight) ((N.card : ℝ≥0) / θ) (by
    rw [card_map]
    linarith) h0
    (normalizedStepFourierKernel S n N U m E₁ E₂)
  have hFiberCardOrComparison : projectiveConv p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' (primePointEmbedding (K := PrimeFieldClosure p) p v) =
      (N.card : ℝ≥0) • u := real_kernel_step_eq_of_measurable_set S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ hIndexPos]
  rw [hFiberCardOrComparison, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, cone_pairing_smul_right, cone_pairing_self, radial_norm_smul]
  push_cast
  grind

open Real in
/-- The distance between a split assembly and the unmodified step is bounded by twice the reciprocal node count times the set-weight norm. -/
theorem dist_split_assembly_le_step_error (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    dist (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := by bound
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hDerivedFiniteness := upper_split_profile_decreasing_of_mem hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have hAdmissibleLowerSplitProfile := lower_split_profile_decreasing_of_bound hW hU hUI hm hε
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h1 := IsLocallyUniform.joint_uniform_fst hl
  have h2 := IsLocallyUniform.snd hl
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
    intro x y h
    rw [← sqrt_sq dist_nonneg, h, sqrt_mul (sq_nonneg _), sqrt_sq (NNReal.coe_nonneg _)]
    simp
  refine (dist_box_le_sum_dist _ _ _ _).trans ?_
  have d1 := key (by rw [dist_sq_assemble_prime_power S hDerivedFiniteness hb h1, upper_split_dist_sq_succ_step hUI hm hε])
  have d2 := key (by rw [dist_sq_assemble_prime_power S hAdmissibleLowerSplitProfile he h2, lower_split_dist_sq_step hUI hm])
  linarith


open Set IsLocallyUniform in
theorem extract_step_from_profile_pair (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L' =
      θ • projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v ⊞₂
        (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
          assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L') := by
  classical
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := joint_uniform_fst hJointUniform
  have hL' := snd hJointUniform
  have hi := indep_generated_of_disjoint_supports hJointUniform
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have ha' := upper_profile_sub_succ_step_decreasing hW hU hUI hm ha hac hScaledDigitWeightLeGap
  have hc' := lower_profile_sub_step_decreasing hW hU hUI hm hc hac hScaledDigitWeightLeGap
  have hMappedStepMeasurable : ∀ {j : ℕ}, IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) → IsBoundedDecreasingDigitProfile n (θ • buildLocalModel j (restrictedIdentityWeight U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i ↦ (h.1 i).const_smul θ, ⟨θ * B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have hUpperReferenceProfile := hMappedStepMeasurable hb
  have hLowerReferenceProfile := hMappedStepMeasurable he
  have hanti : ∀ μ, Antitone fun k ↦ a k μ := fun μ ↦ antitone_nat_of_succ_le fun k ↦ ha.2.2.1 k μ
  have hA : assemblePrimePowerDigitFiltration S n a L = assemblePrimePowerDigitFiltration S n (θ • buildLocalModel (m + 1) (restrictedIdentityWeight U)) L ⊞₂
      assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L := by
    rw [← assemble_prime_power_add S hUpperReferenceProfile ha' hL]
    refine congrFun (assemble_digit_filtration_congr_on S fun i μ hμ ↦ ?_) L
    show a i μ = θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ + (a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ)
    rw [add_tsub_cancel_of_le]
    simp [buildLocalModel]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show restrictedIdentityWeight U μ = μ.toNNReal from indicator_of_mem hμU _]
        exact (hScaledDigitWeightLeGap μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show restrictedIdentityWeight U μ = 0 from indicator_of_notMem hμU _, mul_zero]
        simp
    simp
  have hC : assemblePrimePowerDigitFiltration S n c L' = assemblePrimePowerDigitFiltration S n (θ • buildLocalModel m (restrictedIdentityWeight U)) L' ⊞₂
      assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L' := by
    rw [← assemble_prime_power_add S hLowerReferenceProfile hc' hL']
    refine congrFun (assemble_digit_filtration_congr_on S fun i μ hμ ↦ ?_) L'
    show c i μ = θ * buildLocalModel m (restrictedIdentityWeight U) i μ + (c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ)
    rw [add_tsub_cancel_of_le]
    simp [buildLocalModel]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show restrictedIdentityWeight U μ = μ.toNNReal from indicator_of_mem hμU _]
        exact (hScaledDigitWeightLeGap μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show restrictedIdentityWeight U μ = 0 from indicator_of_notMem hμU _, mul_zero]
        simp
    simp
  have fx := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S hUpperReferenceProfile (E := L))
  have fx' := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha' (E := L))
  have hFirstBasisFiltrationProperties := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha (E := L))
  have hLeftFiltrationGenerated := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hLowerReferenceProfile (E := L'))
  have hFixedLeftBox := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hc' (E := L'))
  rw [paired_assembly_eq_box_of_adapted_basis S hb he (by
    intro i μ _
    simp only [buildLocalModel]
    bound) hE hF, smul_box_distrib, ← assemble_prime_power_smul S hb θ hL, ← assemble_prime_power_smul S he θ hL', hA, hC]
  rw [hA] at hFirstBasisFiltrationProperties
  exact (box_product_identities_of_indep hi fx.1 fx'.1 hFirstBasisFiltrationProperties.1 fx.2 fx'.2 hLeftFiltrationGenerated.2 hFixedLeftBox.2).2.2.symm

open Finset in
/-- The pairing of the step remainders with an off-point step is bounded below by crossed profile valuations less the cost of step removal. -/
theorem step_removed_pairing_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w} (hw : w ≠ v) :
    limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) - 2 * θ * m * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ≤
      conePairing (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
               assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
  classical
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have ha' := upper_profile_sub_succ_step_decreasing hW hU hUI hm ha hac hScaledDigitWeightLeGap
  have hc' := lower_profile_sub_step_decreasing hW hU hUI hm hc hac hScaledDigitWeightLeGap
  refine le_trans (le_of_eq ?_) (profile_overlap_le_adapted_pairing S ha' hc' hb he (by
    intro i μ _
    simp only [buildLocalModel]
    bound) hE hF w)
  have hShiftNonnegative := sum_congr rfl fun i (_ : i ∈ range n) ↦ digit_pairing_eq_after_step_removal hW hU hUI hm ha hc hac hScaledDigitWeightLeGap i
  have hs : ∑ i ∈ range n, (if i < m then 2 * (θ : ℝ) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) else 0) =
      2 * θ * m * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (range n).filter (fun i ↦ i < m) = range m := by
      grind
    grind
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, hs] at hShiftNonnegative
  unfold limitTowerPairing
  simp_all

end ShuktaAnalysis.Cone.ProfileStepRemoval
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation.ConstantProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space
open ShuktaAnalysis.Cone.ProfileStepRemoval

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

/-- Subtracts a constant weight from each profile level below the specified cutoff using truncated subtraction. -/
def subConstantDigitStep (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ ↦ a i μ - buildLocalModel n (fun _ : ℝ ↦ r) i μ

theorem constant_step_bounded_decreasing (n : ℕ) (r : ℝ≥0) : IsBoundedDecreasingDigitProfile n (buildLocalModel n (fun _ : ℝ ↦ r)) := by
  refine ⟨fun i ↦ ?_, ⟨r, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold buildLocalModel
    split_ifs
    · simp
    fun_prop
  · unfold buildLocalModel
    aesop
  · unfold buildLocalModel
    bound
  grind [buildLocalModel]

theorem constant_step_apply_of_lt {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : buildLocalModel n (fun _ : ℝ ↦ r) i μ = r := by
  grind [buildLocalModel]

theorem sub_constant_step_bounded_decreasing (ha : IsBoundedDecreasingDigitProfile n a) (r : ℝ≥0) : IsBoundedDecreasingDigitProfile n (subConstantDigitStep n r a) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i ↦ (ha.1 i).sub ((constant_step_bounded_decreasing n r).1 i), ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩, fun i μ ↦ ?_,
    fun i hi ↦ ?_⟩
  · unfold subConstantDigitStep
    by_cases h : i + 1 < n
    · rw [constant_step_apply_of_lt h, constant_step_apply_of_lt (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      simp
  · funext μ
    simp [subConstantDigitStep, ha.2.2.2 i hi]

/-- A constant below the terminal profile weight can be split off on the digit interval, leaving the truncated difference as the remainder. -/
theorem profile_eq_const_step_add_residual (ha : IsBoundedDecreasingDigitProfile n a) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ openDigitInterval p, a i μ = (buildLocalModel n (fun _ : ℝ ↦ r) + subConstantDigitStep n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k ↦ a k μ := antitone_nat_of_succ_le fun k ↦ ha.2.2.1 k μ
  show a i μ = buildLocalModel n (fun _ : ℝ ↦ r) i μ + (a i μ - buildLocalModel n (fun _ : ℝ ↦ r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [constant_step_apply_of_lt h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [buildLocalModel, if_neg h]
    simp

theorem set_weight_admissible_of_digit_criteria (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    IsDigitWeight p (restrictedIdentityWeight U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩
                                                 exact set_digit_weight_le_prime hW hUI μ⟩⟩

theorem digit_pairing_restrict_add_left (hW : HasExplicitDigitIntervalCriteria) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ} (hγ : IsDigitWeight p γ) :
    digitWeightPairing p (restrictToDigitInterval p (f + g)) γ = digitWeightPairing p (restrictToDigitInterval p f) γ + digitWeightPairing p (restrictToDigitInterval p g) γ := by
  have h : restrictToDigitInterval p (f + g) = restrictToDigitInterval p f + restrictToDigitInterval p g := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp_all [restrictToDigitInterval]
    simp_all [restrictToDigitInterval]
  rw [h, digit_weight_pairing_symm (restrictToDigitInterval p f + restrictToDigitInterval p g) γ, digit_weight_pairing_add_right (restrict_is_digit_weight_of_criteria hW hf hfB) (restrict_is_digit_weight_of_criteria hW hg hgB) hγ,
    digit_weight_pairing_symm γ (restrictToDigitInterval p f), digit_weight_pairing_symm γ (restrictToDigitInterval p g)]

/-- The pairing of a profile sum with a cutoff step plus the lower terminal contribution equals the separate pairings at consecutive cutoffs. -/
theorem digit_pairing_add_succ_step_eq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) m i :
    digitWeightPairing p (restrictToDigitInterval p ((a + c) i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
            (if i = m then digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictedIdentityWeight U) else 0) =
      digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
        digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i)) := by
  have hcg : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by simpa using restrict_scaled_set_weight_eq_self hUI (1 : ℝ≥0)
  obtain ⟨profileUpperBound, hCellCircuitBounds⟩ := ha.2.1
  obtain ⟨localUpperBound, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show buildLocalModel m (restrictedIdentityWeight U) i = restrictedIdentityWeight U by grind [buildLocalModel],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by grind [buildLocalModel], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact digit_pairing_restrict_add_left hW (ha.1 i) (hc.1 i) (hCellCircuitBounds i) (hBc i) (set_weight_admissible_of_digit_criteria hW hU hUI)
  · subst h
    rw [show buildLocalModel i (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel], show buildLocalModel (i + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel],
      if_pos rfl, hcg, restrict_digit_interval_zero]
    simp [digit_pairing_right_zero_eq]
  · rw [show buildLocalModel m (restrictedIdentityWeight U) i = 0 by grind [buildLocalModel],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = 0 by grind [buildLocalModel], if_neg h.ne', restrict_digit_interval_zero]
    simp [digit_pairing_right_zero_eq]

open Finset in
/-- The valuation against consecutive steps splits into the combined profile valuation below the cutoff and one extra lower-profile digit pairing. -/
theorem profile_pairing_adjacent_steps_eq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {m} (hm : m < n) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) =
      limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) := by
  have h := sum_congr rfl fun i (_ : i ∈ range n) ↦ digit_pairing_add_succ_step_eq hW hU hUI ha hc m i
  simp [sum_add_distrib] at h
  aesop

open Set in
/-- Removing a constant from the upper profile splits the per-digit step pairing into the removed constant term and the residual overlap terms. -/
theorem digit_pairing_eq_after_const_split (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ)
    (hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    digitWeightPairing p (restrictToDigitInterval p ((a + c) i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
            (if i = m then digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictedIdentityWeight U) else 0) =
      (if i < m then digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) else 0) +
        (digitWeightPairing p (restrictToDigitInterval p ((subConstantDigitStep n r a + c) i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
          digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
            (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) := by
  have hγ := set_weight_admissible_of_digit_criteria hW hU hUI
  have hcg : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by simpa using restrict_scaled_set_weight_eq_self hUI (1 : ℝ≥0)
  have ha' := sub_constant_step_bounded_decreasing ha r
  obtain ⟨profileUpperBound, hCellCircuitBounds⟩ := ha'.2.1
  obtain ⟨localUpperBound, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have hTorsionOrPointwiseSum : i < n := by omega
    rw [show buildLocalModel m (restrictedIdentityWeight U) i = restrictedIdentityWeight U by grind [buildLocalModel],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by grind [buildLocalModel], tsub_self, restrict_digit_interval_zero,
      if_neg h.ne, if_pos h]
    simp only [digit_pairing_right_zero_eq,         hcg, add_zero]
    have hsum : restrictToDigitInterval p ((a + c) i) = restrictToDigitInterval p ((fun _ : ℝ ↦ r) + (subConstantDigitStep n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp [restrictToDigitInterval, indicator_of_mem hμ]
        rw [profile_eq_const_step_add_residual             ha hra i μ hμ]
        simp [constant_step_apply_of_lt hTorsionOrPointwiseSum, add_assoc]
      simp_all [restrictToDigitInterval]
    rw [hsum]
    exact digit_pairing_restrict_add_left hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ ↦ le_rfl) (B' := profileUpperBound + localUpperBound)
      (fun μ ↦ add_le_add (hCellCircuitBounds i μ) (hBc i μ)) hγ
  · subst h
    rw [show buildLocalModel i (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel], show buildLocalModel (i + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, restrict_digit_interval_zero]
    simp [digit_pairing_right_zero_eq]
    unfold digitWeightPairing
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · simp only [restrictToDigitInterval, indicator_of_mem (hUI hμU), Pi.inf_apply]
      rw [inf_eq_right.2 (by
        unfold subConstantDigitStep
        rw [constant_step_apply_of_lt hm]
        exact le_tsub_of_add_le_right (hCardMulLoEq μ hμU))]
    · simp [restrictedIdentityWeight, indicator_of_notMem hμU]
  · rw [show buildLocalModel m (restrictedIdentityWeight U) i = 0 by grind [buildLocalModel],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = 0 by grind [buildLocalModel], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, restrict_digit_interval_zero]
    simp [digit_pairing_right_zero_eq]

open Finset in
/-- Removing a constant from the upper profile splits the step valuation into a constant contribution and the residual profile and overlap pairings. -/
theorem profile_valuation_eq_after_const_split (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ)
    (hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) =
      m * digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) +
        (limitTowerPairing p n (subConstantDigitStep n r a + c) (buildLocalModel m (restrictedIdentityWeight U)) +
          ∑ i ∈ range n, digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
            (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) := by
  have h := sum_congr rfl fun i (_ : i ∈ range n) ↦ digit_pairing_eq_after_const_split hW hU hUI ha hc hm hra hCardMulLoEq i
  have hs : ∑ i ∈ range n, (if i < m then digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) else 0) =
      m * digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (range n).filter (fun i ↦ i < m) = range m := by
      grind
    simp_all
  simp [sum_add_distrib] at h
  aesop

end ShuktaAnalysis.Cone.PartitionedFourierApproximation.ConstantProfileExtraction
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

/-- Keeps digit zero and clips each subsequent value from above by its average with the preceding value of the second profile. -/
def midpointLowerProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ ↦ min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

/-- Raises the second profile at each digit to at least its average with the next value of the first profile. -/
def midpointUpperProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ ↦ max (c m μ) ((a (m + 1) μ + c m μ) / 2)

/-- Sums the squared logarithmic digit norms of the positive gaps between the shifted first profile and the second profile. -/
def shiftedDigitGapEnergy (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) :=
  ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m))

private theorem bounded_midpoint_lower_profile (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) : IsBoundedDecreasingDigitProfile (n + 1) (midpointLowerProfile a c) := by
  obtain ⟨hLiftValueMemClosure, ⟨A, hA⟩, hUpperProfileAntitone, hProfileVanishes⟩ := ha
  obtain ⟨hBoxCompatibility, -, ac, zc⟩ := hc
  refine ⟨fun m ↦ ?_, ⟨A, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · cases m with
    | zero => aesop
    | succ m => exact (hLiftValueMemClosure (m + 1)).min (((hLiftValueMemClosure (m + 1)).add (hBoxCompatibility m)).div_const 2)
  · cases m with
    | zero => aesop
    | succ m => grind [midpointLowerProfile]
  · cases m with
    | zero => simp_all [midpointLowerProfile]
    | succ m =>
      exact min_le_min (hUpperProfileAntitone (m + 1) μ) (by bound)
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp_all [midpointLowerProfile]

private theorem bounded_midpoint_upper_profile (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) : IsBoundedDecreasingDigitProfile (n + 1) (midpointUpperProfile a c) := by
  obtain ⟨hLiftValueMemClosure, ⟨A, hA⟩, hUpperProfileAntitone, hProfileVanishes⟩ := ha
  obtain ⟨hBoxCompatibility, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m ↦ (hBoxCompatibility m).max (((hLiftValueMemClosure (m + 1)).add (hBoxCompatibility m)).div_const 2), ⟨A + C, fun m μ ↦ ?_⟩,
    fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := by simp
      _ ≤ A + C := by grind
  · exact max_le_max (ac m μ) (by bound)
  · funext μ
    simp [midpointUpperProfile, zc m (by omega), hProfileVanishes (m + 1) (by omega)]

private theorem midpoint_lower_succ_le_upper a c m μ : midpointLowerProfile a c (m + 1) μ ≤ midpointUpperProfile a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

open Finset in
/-- The sum of the two squared profile displacements equals half the shifted digit gap energy. -/
private theorem midpoint_profile_dist_sq_sum (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) :
    submoduleDimensionGap p (n + 1) a (midpointLowerProfile a c) + submoduleDimensionGap p (n + 1) c (midpointUpperProfile a c) = shiftedDigitGapEnergy p n a c / 2 := by
  have key : ∀ m, digitWeightDistSq p (restrictToDigitInterval p (a (m + 1))) (restrictToDigitInterval p (midpointLowerProfile a c (m + 1))) =
      digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m)) / 4 ∧
      digitWeightDistSq p (restrictToDigitInterval p (c m)) (restrictToDigitInterval p (midpointUpperProfile a c m)) =
      digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp [digitWeightDistSq, digitWeightPairing]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem h, Pi.sub_apply, midpointLowerProfile]
        rw [DigitAssemblyMidpoints.sq_sub_min_average_eq_tsub_sq_div_four]
        ring
      · simp [restrictToDigitInterval, h]
    · simp [digitWeightDistSq, digitWeightPairing]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem h, Pi.sub_apply, midpointUpperProfile]
        rw [DigitAssemblyMidpoints.sq_sub_max_average_eq_tsub_sq_div_four]
        ring
      · simp [restrictToDigitInterval, h]
  have h0 : digitWeightDistSq p (restrictToDigitInterval p (a 0)) (restrictToDigitInterval p (midpointLowerProfile a c 0)) = 0 := by
    simp [midpointLowerProfile, digitWeightDistSq]
  have hn : digitWeightDistSq p (restrictToDigitInterval p (c n)) (restrictToDigitInterval p (midpointUpperProfile a c n)) = 0 := by
    have h1 := hc.2.2.2 n le_rfl
    have h2 := ha.2.2.2 (n + 1) le_rfl
    have h3 : midpointUpperProfile a c n = 0 := by
      funext μ
      simp_all [midpointUpperProfile]
    simp_all [digitWeightDistSq]
  unfold submoduleDimensionGap shiftedDigitGapEnergy
  rw [sum_range_succ', sum_range_succ, h0, hn, add_zero, add_zero, ← sum_add_distrib,
    sum_div]
  grind

/-- The clipped profiles give the same box sum after a unit shear divisible by the prime. -/
private theorem clipped_profile_box_eq_shear (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ =
      assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ := by
  have h := assemble_box_eq_of_unit_shear S (bounded_midpoint_lower_profile ha hc) (bounded_midpoint_upper_profile ha hc) 1
    (fun m μ _ ↦ by simpa using midpoint_lower_succ_le_upper a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simp_all

open DigitAssemblyMidpoints in
/-- Both endpoint box sums have squared distance equal to half the shifted digit gap energy from the clipped box sum. -/
private theorem shear_dist_sq_to_midpoint_profiles (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂) ^ 2 = shiftedDigitGapEnergy p n a c / 2 ∧
      dist (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂) ^ 2 = shiftedDigitGapEnergy p n a c / 2 := by
  have hc1 := bounded_decreasing_profile_mono_depth hc (Nat.le_succ n)
  have hA := bounded_midpoint_lower_profile ha hc
  have hC := bounded_midpoint_upper_profile ha hc
  constructor
  · rw [box_assembly_dist_sq_eq_profile_sum S ha hA hc1 hC hE, midpoint_profile_dist_sq_sum ha hc]
  · rw [← clipped_profile_box_eq_shear S ha hc hE β κ,
      box_assembly_dist_sq_eq_profile_sum S ha hA hc1 hC (WeightedDigitAssembly.joint_uniform_add_left hE β _), midpoint_profile_dist_sq_sum ha hc]

/-- Twice the shifted profile gap energy bounds the squared distance between the original and sheared box sums from below. -/
private theorem two_gap_energy_le_shear_dist_sq (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * shiftedDigitGapEnergy p n a c ≤
      dist (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) ^ 2 := PrimeDigitShears.prime_shear_dist_sq_ge_gap_energy S ha hc hE β κ

/-- The midpoint of the original and sheared box sums is assembled from the two clipped digit profiles. -/
theorem mid_shear_box_eq_clipped_profiles (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) =
      assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ := by
  have h := shear_dist_sq_to_midpoint_profiles S ha hc hE β κ
  exact DigitAssemblyMidpoints.mid_eq_of_equal_dist_sq_and_lower h.1 h.2 (two_gap_energy_le_shear_dist_sq S ha hc hE β κ)













end ShuktaAnalysis.Cone
end
end
end
end
