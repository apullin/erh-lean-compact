module

public import Shukta.DigitFiltration.Profiles.LogarithmicPairings
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Decomposes pairs of digit assemblies by layer overlaps and computes exact pairings at distinct adapted projective points. -/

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
