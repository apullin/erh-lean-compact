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

private theorem pairing_assemble_boxes {L R : DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform (commonRefinement L R))
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) :
    conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c R)
      (assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e R) =
      limitTowerPairing p n a b + limitTowerPairing p n c e := by
  simpa [assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two, Fin.sum_univ_two] using
    pairing_digit_box_eq_sum S (FiniteGradedFamilyFiltration.bounded_decreasing_profile_pair_eval ha hc)
      (FiniteGradedFamilyFiltration.bounded_decreasing_profile_pair_eval hb he) hU.uniform_fin_two_tuple_of_pair

section OrderedProfiles

variable {x y : ℕ → ℝ → ℝ≥0}
  (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y)
  (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ)
  (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
  (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) (w : OnePoint (ZMod p))

include hx hy hyx hb he hE hg

open ZMod Units in
private theorem graded_slice_eq_projector_image
    (hbe : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    (hw : 0 < n → ¬ IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])) :
    conePairing (assemblePrimePowerDigitFiltration S n x (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ assemblePrimePowerDigitFiltration S n y (windowLogLinearForm (g 1) ![E₁, E₂])) (projectiveDigitPair S n b e E₁ E₂ w) =
      limitTowerPairing p n x e + limitTowerPairing p n y b := by
  cases n with
  | zero => simp [limitTowerPairing, assemblePrimePowerDigitFiltration]
  | succ n =>
    obtain ⟨α, β, γ, δ, hL, hL', hdet⟩ := exists_unit_det_in_projective_coords g hg E₁ E₂ w
    have hBeta : IsUnit β := by
      rw [is_unit_iff_lowest_digit_ne_zero, zero_digit_eq_cast_hom]
      intro h0
      have hd := (is_unit_iff_lowest_digit_ne_zero _).1 hdet
      simp only [zero_digit_eq_cast_hom, map_sub, map_mul, h0, zero_mul, sub_zero] at hd
      exact hw (Nat.succ_pos _) ⟨g, hg, rfl, rfl, mk0 _ (left_ne_zero_of_mul hd), fun ω ↦ by
        simp only [hL, zero_digit_eq_cast_hom, map_add, map_mul, h0, zero_mul, add_zero, val_mk0]⟩
    let X := projectiveLinearDigit E₁ E₂ w
    let Y := projectiveComplementDigit E₁ E₂ w
    have hXY := (projective_pair_uniform_and_equivalent hE w).1
    obtain ⟨Δ, hDet⟩ := hdet
    let L ω := β * Y ω + α * X ω
    let R ω := γ * X ω + δ * Y ω
    have hU := FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)
    rw [funext (fun ω ↦ (hL ω).trans (add_comm ..)), funext hL'] at hU ⊢
    have left := assemble_box_eq_of_unit_shear S hy hx 0 (by simpa using hyx) (hBeta.mul (Δ⁻¹).isUnit).neg.unit (δ * ↑Δ⁻¹) hU.swap
    have right := assemble_box_eq_of_unit_shear S he hb 0 (by simp_all) hBeta.unit α hXY.swap
    simp only [Fin.val_zero, pow_zero, one_mul, IsUnit.unit_spec] at left right
    have helim : (fun ω ↦ -(β * ↑Δ⁻¹) * R ω + δ * ↑Δ⁻¹ * L ω) = X := by
      grind [inv_mul]
    rw [helim] at left
    rw [projectiveDigitPair, indexedStep, ← right.trans (cone_box_comm ..),
      ← (cone_box_comm ..).trans (left.trans (cone_box_comm ..))]
    exact pairing_assemble_boxes S (WeightedDigitAssembly.joint_uniform_add_left hXY.swap hBeta.unit α) hx hy he hb

end OrderedProfiles

open Finset in
/-- Reconstructs an assembly from an array whose row sums are its successive digit weights. -/
private theorem box_sum_overlap_left_eq_assembly {E} (hE : IsLocallyUniform E)
    {γ : ℕ → ℕ → ℝ → ℝ≥0} (hγ : ∀ j k, IsSupportedDigitWeight p (γ j k))
    (hrow : ∀ m, restrictToDigitInterval p (a m - a (m + 1)) = ∑ k ∈ range (n + 1), γ (m + 1) k) :
    (finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n j E) =
      assemblePrimePowerDigitFiltration S n a E := by
  have flat := (S.small_bias_cone_is_flat hE).1
  rw [finset_box_range_succ_head flat _ fun j hj ↦
    flat.finset_box_fold_mem_cone fun k _ ↦ Cone.gen (Or.inl ⟨_, _, hγ j k, hj, rfl⟩),
    finset_box_fold_eq_zero fun k _ ↦ S.lifted_level_zero (hγ _ _) hE,
    box_zero_left, assemblePrimePowerDigitFiltration]
  exact DigitFiltrations.finset_box_fold_congr_on fun m hm ↦ by
    rw [hrow, S.partial_digit_finset_sum_eq_box (fun k _ ↦ hγ _ k) (mem_range.1 hm) hE]

open ShuktaAnalysis.DigitProfilePairing Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone ShuktaAnalysis.Cone.Order in
open ShuktaAnalysis.DigitProfilePairing Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone ShuktaAnalysis.Cone.Order in
open Matrix Finset Equiv FiniteDigitModels in
/-- A profile valuation plus its digitwise overlap correction bounds the pairing with an interleaved projective filtration from below. -/
theorem profile_overlap_le_adapted_pairing (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) ≤
      conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (projectiveDigitPair S n b e E₁ E₂ w) := by
  classical
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)
  have hbe := fun i μ hin ↦ (hint i μ hin).1
  obtain ⟨_, flat, h1, h2⟩ := weighted_basis_pair_mem_of_unit_pairs S hU
  have overlap := is_small_bias_profile_overlap (p := p) ha hc
  have lmem j (hj : j ∈ range (n + 1)) k := h1 _ (Cone.gen (Or.inl ⟨_, _, overlap j k, by simpa using hj, rfl⟩))
  have rmem j k (hk : k ∈ range (n + 1)) := h2 _ (Cone.gen (Or.inl ⟨_, _, overlap j k, by simpa using hk, rfl⟩))
  have right := box_sum_overlap_left_eq_assembly S hU.snd (fun k j ↦ overlap j k) (sum_profile_overlap_col ha hc)
  rw [← finset_box_comm_of_mem_flat flat _ _ (fun j _ k hk ↦ rmem j k hk)] at right
  have overlap_valuation_eq_of_tail_formulas (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
        (if i < j then digitProfileOverlap p a c j j' μ else 0) = restrictToDigitInterval p (a i) μ) (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
        (if i < j' then digitProfileOverlap p a c j j' μ else 0) = restrictToDigitInterval p (c i) μ) (hJointTailEstimate : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
        (if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) = min (restrictToDigitInterval p (a i) μ) (restrictToDigitInterval p (c i) μ)) : ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
        (limitTowerPairing p n (buildLocalModel (max j j') (digitProfileOverlap p a c j j')) e + limitTowerPairing p n (buildLocalModel (min j j') (digitProfileOverlap p a c j j')) b) =
        limitTowerPairing p n (a + c) e + ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) := open Finset in by
    have H := is_small_bias_profile_overlap (p := p) ha hc
    let g := digitProfileOverlap p a c
    unfold limitTowerPairing
    simp only [← sum_add_distrib]
    rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    have he' := digit_weight_restrict_profile (p := p) he i
    have hd := digit_weight_restrict_profile_sub (p := p) hb he i
    have tail (P : ℕ → ℕ → Prop) [DecidableRel P] {d} (D : IsSupportedDigitWeight p d) :
        digitWeightPairing p (fun μ ↦ ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), if P j k then g j k μ else 0) d =
        ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), if P j k then digitWeightPairing p (g j k) d else 0 := by
      have h := ProjectiveProfileDecomposition.digitWeightPairing_sum_smul
        (range (n+1) ×ˢ range (n+1)) (fun x ↦ if P x.1 x.2 then 1 else 0)
        (fun x ↦ g x.1 x.2) (fun x _ ↦ (H x.1 x.2).1) D.1
      simp [sum_product, ite_smul, apply_ite, ite_mul, FlatWindowPairing.digit_weight_pairing_comm d] at h
      rw [← h]
      congr 1
      ext
      simp [Finset.sum_apply, ite_apply]
    have h := tail (fun j k ↦ i < j ∧ i < k) hd
    simp only [g, hJointTailEstimate] at h
    have hmin : restrictToDigitInterval p (a i ⊓ c i) = fun μ ↦ min (restrictToDigitInterval p (a i) μ) (restrictToDigitInterval p (c i) μ) :=
      funext fun μ ↦ by simp [restrict_digit_interval_apply]; aesop
    rw [Pi.add_apply, restrict_digit_interval_add,
      digit_weight_pairing_add_left he' (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i),
      ← funext (hI1 i), ← funext (hI2 i), tail (fun j _ ↦ i < j) he', tail (fun _ k ↦ i < k) he', hmin, h]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    have add := supported_digit_weight_pairing_add_right (H j k) he' hd
    rw [restrict_digit_add_tsub_of_le (hbe i)]
    simp only [g, buildLocalModel]
    have z f : digitWeightPairing p (restrictToDigitInterval p 0) f = 0 := by simp [restrictToDigitInterval, digitWeightPairing]
    split_ifs <;> simp only [restrict_digit_eq_of_zero_outside (H j k).2, z, add] <;> grind
  rw [← box_sum_overlap_left_eq_assembly S hU.joint_uniform_fst overlap (sum_profile_overlap_row ha hc), ← right,
    ← flat.finset_box_fold_pointwise_box (fun j hj ↦ flat.finset_box_fold_mem_cone fun j' _ ↦ lmem j hj j')
      (fun j _ ↦ flat.finset_box_fold_mem_cone fun j' hj' ↦ rmem j j' hj'),
    DigitFiltrations.finset_box_fold_congr_on (fun j hj ↦
      (flat.finset_box_fold_pointwise_box (fun j' _ ↦ lmem j hj j') (fun j' hj' ↦ rmem j j' hj')).symm),
    cone_pairing_comm,
    ← overlap_valuation_eq_of_tail_formulas
      (profile_overlap_sum_left_tail ha hc) (profile_overlap_sum_right_tail ha hc) (profile_overlap_joint_tail_eq_min ha hc)]
  refine le_trans ?_ (pairing_finset_box_fold _ _ _)
  refine sum_le_sum fun j hj ↦ le_trans ?_ (pairing_finset_box_fold _ _ _)
  refine sum_le_sum fun j' hj' ↦ ?_
  simp at hj hj'
  have hw := overlap j j'
  obtain ⟨B, hB⟩ := hw.1.2
  have hBound : ∃ B, ∀ μ, digitProfileOverlap p a c j j' μ ≤ B := ⟨B, fun μ ↦ by
    by_cases hin : μ ∈ openDigitInterval p
    · exact hB ⟨μ, ⟨hin.1.le, hin.2⟩, rfl⟩
    · simp [hw.2 μ hin]⟩
  have assemble {k} {F} (hk : k ≤ n) (hF : IsLocallyUniform F) :=
    assemble_prefix_eq_partial_digit S hw.1.1 hBound hk hF
  rw [restrict_digit_eq_of_zero_outside hw.2] at assemble
  rw [cone_pairing_comm, ← assemble hj hU.joint_uniform_fst, ← assemble hj' hU.snd]
  have step {k} (hk : k ≤ n) := is_bounded_decreasing_prefix_profile hw.1.1 hBound hk
  have profile_pairing_cross_le_parallel {x y : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y) (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ) : limitTowerPairing p n x e + limitTowerPairing p n y b ≤ limitTowerPairing p n x b + limitTowerPairing p n y e := open Finset in by
    unfold limitTowerPairing
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [restrict_digit_add_tsub_of_le (hbe i), supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hx i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i),
      supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hy i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i), restrict_digit_add_tsub_of_le (hyx i),
      digit_weight_pairing_add_left (digit_weight_restrict_profile_sub hb he i) (digit_weight_restrict_profile hy i) (digit_weight_restrict_profile_sub hx hy i)]
    linarith [digit_weight_pairing_nonneg (p := p) (restrictToDigitInterval p (x i - y i)) (restrictToDigitInterval p (b i - e i))]
  have lower {i k} (hi : i ≤ n) (h : k ≤ i)
      (G : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hG : IsUnit G.det) :=
    have X := step hi
    have Y := step (h.trans hi)
    if hF : IsProjectiveAdaptedBasis E₁ E₂ w (windowLogLinearForm (G 0) ![E₁, E₂]) (windowLogLinearForm (G 1) ![E₁, E₂]) then
      (profile_pairing_cross_le_parallel X Y
        (fun m μ _ ↦ by unfold buildLocalModel; bound)).trans_eq
        ((pairing_assemble_boxes S (joint_uniform_of_unit_pair_matrix hE
          ((Matrix.isUnit_iff_isUnit_det G).2 hG)) X Y hb he).symm.trans
            (congrArg (conePairing _) (paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF)).symm)
    else (graded_slice_eq_projector_image S X Y
      (fun m μ _ ↦ by unfold buildLocalModel; bound) hb he hE G hG w hbe (fun _ ↦ hF)).ge
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact lower hj h g hg
  · rw [max_eq_right h, min_eq_left h, cone_box_comm]
    exact lower hj' h (g.submatrix (swap 0 1) id) (by simpa [det_permute] using hg.neg)

open Finset in
/-- Filtrations at distinct projective points have an exact pairing given by a profile valuation and a digitwise overlap correction. -/
theorem pairing_eq_of_distinct_adapted_points (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ m, ∀ μ ∈ openDigitInterval p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {w} (hw : w ≠ v) :
    conePairing (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (projectiveDigitPair S n b e E₁ E₂ w) =
      limitTowerPairing p n (a + c) e + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have hbe := fun i μ hin ↦ (hint i μ hin).1
  rw [graded_slice_eq_projector_image S ha hc hca hb he hE g hg w hbe (by
    rintro hn ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, hchange⟩ := exists_unit_projective_coordinate_change (E₁ := E₁) (E₂ := E₂) hw.symm
    obtain ⟨ω, h0, h1⟩ := exists_sample_of_joint_uniform_pair (projective_pair_uniform_and_equivalent hE v).1 0 1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    apply mul_ne_zero u'.ne_zero ((is_unit_iff_lowest_digit_ne_zero _).1 β.isUnit)
    simpa [hchange, h0, h1, zmodBaseDigit] using (hu' ω).symm.trans (hu ω))]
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
  have hu := locally_uniform_pair_iff.1 hU
  simp (disch := assumption) only [multidigit_assembly_eq_core_image w P hP,
    ← (w.core P).core_map_partitionFiltration,
    ← level_slice_support_complement (w.core P), ← (w.core P).core_map_smul, ← (w.core P).core_map_box,
    (w.core P).isometry_core_filtration_map.dist_eq]
  refine dist_split_box_le_of_approx_partitions (w.sys P hP) hA (fun α μ _ ↦ hT α μ) hd
    integerNodeProjectiveConv hZ' hX hX' hU h₁ h₁' ?_ ?_
  all_goals
    refine multidigit_projection_dist_le_coupling (w.sys P hP) (fun α ↦ ?_) (fun α i μ ↦ ?_) ?_ ?_
      (f := ?_) hMismatchToleranceNonneg hτ₁ ?_
    any_goals first | exact hf | exact hf'
    · first | exact bounded_decreasing_profile_min_const (hA α) θ | exact bounded_decreasing_profile_tsub (hA α) θ
    · refine le_trans ?_ (hShiftNonneg α i μ)
      first | exact min_le_left _ _ | exact tsub_le_self
    · first | exact hu.1.joint_uniform_fst | exact hu.2.1.joint_uniform_fst
    · assumption

end ShuktaAnalysis
namespace ShuktaAnalysis

open Set in
private theorem log_interval_integral {p : ℕ} {f : ℝ → ℝ}
    (hf : ∀ μ ∉ Ioo (1 : ℝ) p, f μ = 0) :
    ∫ μ in Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Ioi (0 : ℝ), f μ / μ := by
  rw [← restrict_Ioo_eq_restrict_Ico]
  simp_rw [← div_eq_inv_mul]
  symm
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ h ↦ one_pos.trans h.1) fun μ h ↦ by simp [hf μ h.2]

/-- The digit profile error is bounded by the sum of the squared logarithmic integral errors of the individual levels. -/
theorem profile_error_le_sum_log_integrals (p n : ℕ) [Fact p.Prime] {a b : ℕ → ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) (hC : ∀ i μ, a i μ ≤ C ∧ b i μ ≤ C)
    (hs : ∀ i μ, (a i μ ≠ 0 ∨ b i μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    Cone.submoduleDimensionGap p n a b ≤ ∑ i ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a i μ : ℝ) - b i μ) ^ 2 / μ := open Set Shukta NNReal DigitFiltrationSynthesis Real in by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let G μ := ((a i μ : ℝ) - b i μ) ^ 2 / μ
  have hf := ha i
  have hg := hb i
  have hs := hs i
  have hI : Integrable G := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc lo hi) ?_ (fun μ hin ↦ by grind)
    refine Measure.integrableOn_of_bounded (M := C ^ 2 / lo) (by simp) (by fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun μ hin ↦ ?_
    rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (hlo.trans_le hin.1).le), ← sq_abs]
    gcongr
    · exact abs_sub_le_of_nonneg_of_le (by positivity) (hC i μ).1 (by positivity) (hC i μ).2
    · exact hin.1
  rw [digitWeightDistSq, DigitWeightTrim.integral_logDigitMeasure_eq_Ico,
    ← restrict_Ioo_eq_restrict_Ico]
  refine (setIntegral_congr_fun measurableSet_Ioo ?_).le.trans
    (setIntegral_mono_set hI.integrableOn ?_ (.of_forall fun μ h ↦ one_pos.trans h.1))
  · intro μ h
    simp [restrictToDigitInterval, openDigitInterval, h, div_eq_inv_mul]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun μ hin ↦ div_nonneg (sq_nonneg _) hin.le

open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem bounded_decreasing_digit_profile_zero n : IsBoundedDecreasingDigitProfile n 0 := Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero n

open Function in
theorem uniform_family_comp_injective {τ} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Injective i) {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α ↦ E α o) :
    IsLocallyUniform fun o β ↦ E (i β) o := hE.of_reindexing hi

open ZMod in
theorem lower_truncation_uniform {P : Nat.Primes} {j n} (hjn : j ≤ n) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α ↦ E α o) : IsLocallyUniform fun o α ↦ reducedSubspaceHom (P : ℕ) j (E α o) := by
  let g := castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  simp_rw [zmod_truncate_eq_cast_hom hjn]
  exact hE.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.compLeft g.toAddMonoidHom σ)
    (ringHom_surjective g).comp_left)

/-- A profile supported through a smaller digit order gives the same filtration after reducing the residue variables to that order. -/
theorem ShuktaAnalyticData.digit_filtration_eq_reduce_order (w : ShuktaAnalyticData) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsBoundedDecreasingDigitProfile j (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α ↦ E α o) :
    w.assembleDigitBox P n a E = w.assembleDigitBox P j a (fun α o ↦ reducedSubspaceHom (P : ℕ) j (E α o)) := by
  unfold ShuktaAnalyticData.assembleDigitBox
  congr 1
  funext α
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h
  · exact congrArg _ (Cone.assemble_prime_power_eq_reduction (w.sys P h) (ha α) hjn ((IsLocallyUniform.trivialObject hE α))).2
  simp

end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)


theorem restrictToDigitInterval_eq_self {p : ℕ} (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : restrictToDigitInterval p γ = γ := by
  rw [restrictToDigitInterval, hW.1 p, Set.indicator_eq_self]
  exact fun μ h ↦ (hγ μ h).imp_right (·.trans_le hlo)

theorem integral_logDigitMeasure_eq_div {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logDigitMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [DigitWeightTrim.integral_logDigitMeasure_eq_Ico]
  exact log_interval_integral fun μ h ↦ by_contra (h ∘ hf μ)

/-- Logarithmic inner product of two n-level digit profiles integrated against dμ / μ on (0, ∞). -/
def logProfilePairing (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * b m μ / μ

/-- Logarithmic total valuation of an n-level digit profile integrated against dμ / μ on (0, ∞). -/
def logTotalValuation (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) / μ

theorem coneDigitPairing_eq_logProfilePairing {p : ℕ} [Fact p.Prime] (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.limitTowerPairing p n a b = logProfilePairing n a b := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [restrictToDigitInterval_eq_self hW hlo (ha m), restrictToDigitInterval_eq_self hW hlo (hb m)]
  exact integral_logDigitMeasure_eq_div fun μ hne ↦ (ha m μ (by simp_all)).imp_right (·.trans_le hlo)

/-- Updates the i-th residue pattern coordinate by adding s times the j-th coordinate. -/
def shearResidueTuple {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (s : ZMod m) :
    σ → DigitSampleSpace → ZMod m :=
  Function.update E i fun ω ↦ E i ω + s * E j ω

/-- Sums the prime-p cone self-pairings across a finite family of digit profiles. -/
def sumConeSelfPairing (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.limitTowerPairing p n (b α) (b α)

/-- Sums the prime-p cone total valuations across a finite family of digit profiles. -/
def sumConeTotalValuation (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.totalValuation p n (b α)

/-- Sums over n levels the prime-p digit-interval integral of the difference between two profiles. -/
def restrictedProfileDiffSum (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in DigitFiltrationSynthesis.openDigitInterval p, ((a m μ : ℝ) - c m μ)

/-- Sums the logarithmic self-pairings across a finite family of digit profiles. -/
def sumLogSelfPairing (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, logProfilePairing n (b α) (b α)

/-- Sums the logarithmic total valuations across a finite family of digit profiles. -/
def sumLogTotalValuation (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, logTotalValuation n (b α)

/-- Sums over n levels the integral on (0, ∞) of the difference between two digit profiles. -/
def profileDiffIntegralSum (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

/-- Step weight of a step-box union truncated above 3 * hi / P and capped by s / S.f i. -/
def truncatedStepWeight (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

/-- Digit profile formed by shifting levels of a prime-truncated step-box union by k and rescaling. -/
def shiftedStepBoxProfile (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (MatchesOrbitActivity : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ ↦ ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity).toNNReal) * (g.encodedInput i).indicator 1 μ



attribute [-instance] PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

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

open StepTruncationTransferData in
attribute [instance] neZero_stepH neZero_coarseD neZero_intermModulus neZero_coarse_mul_h_sq

namespace ScalarCarryProb

theorem uniformEventProb_mono_of_imp {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono h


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

open Set Finset in
/-- Computes the logarithmic integral of a grid step-indicator sum over (0, ∞). -/
theorem setIntegral_stepIndicatorSum_div (g : IsScaledIntegral) (u : ℕ → ℝ) :
    ∫ μ in Ioi (0 : ℝ), stepIndicatorSum g u μ / μ = g.η * ∑ i ∈ range g.K, u i := open Real in by
  have h0 x := mul_pos g.base_scale_pos (exp_pos x)
  simp_rw [stepIndicatorSum, sum_div, div_eq_mul_inv, ← indicator_const_mul, ← indicator_mul_left,
    Pi.one_apply, mul_one, mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  swap
  · exact (((continuousOn_const.div continuousOn_id fun x hx ↦ ((h0 _).trans_le hx.1).ne').integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).integrableOn
  unfold IsScaledIntegral.encodedInput
  refine sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (h0 _).le)),
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (by nlinarith [g.log_step_pos])) g.base_scale_pos.le)]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (h0 _) (h0 _), mul_div_mul_left _ _ g.base_scale_pos.ne', ← exp_sub, log_exp]
  ring

open Finset in
theorem valuation_pairing_eq_prime_factor_sum {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {MatchesOrbitActivity : ℝ} (hWitnessEstimate : 0 < MatchesOrbitActivity) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.valuationFiltrationPairingSum hi s P = MatchesOrbitActivity * (logProfilePairing n S.prefixAggregate (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0) -
      logTotalValuation n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1)) := open Real in by
  have hc : ∀ k m μ, (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ : ℝ) =
      stepIndicatorSum g (fun i ↦ ((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity) μ := fun k m μ ↦ by
    unfold shiftedStepBoxProfile stepIndicatorSum
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    rw [coe_toNNReal _ (by
      unfold truncatedStepWeight
      bound [g.base_scale_pos])]
    rfl
  have hp : ∀ m μ, (S.prefixAggregate m μ : ℝ) = stepIndicatorSum g (fun i ↦ if m < S.f i then (S.φ i : ℝ) else 0) μ := fun m μ ↦ by
    unfold StepBoxUnion.prefixAggregate stepIndicatorSum
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    aesop
  have hm u v μ : stepIndicatorSum g u μ * stepIndicatorSum g v μ = stepIndicatorSum g (fun i ↦ u i * v i) μ := by
    unfold stepIndicatorSum
    by_cases! h : ∃ i < g.K, μ ∈ g.encodedInput i
    · obtain ⟨i, hi, h⟩ := h
      simp [grid_indicator_sum_eq_of_mem g _ hi h]
    · simp [grid_indicator_sum_eq_zero g _ h]
  simp only [logProfilePairing, logTotalValuation, hc, hp, hm, setIntegral_stepIndicatorSum_div, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  unfold StepBoxUnion.valuationFiltrationPairingSum
  rw [sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  trans g.η * (truncatedStepWeight g S hi s P i * ((S.φ i : ℝ) * S.f i))
  · symm
    unfold truncatedStepWeight
    by_cases hPhi : S.φ i = 0 <;> by_cases hf : S.f i = 0 <;> simp [hPhi, hf, min_eq_left hs]
    have hp : (0 : ℝ) < S.f i := by positivity
    have key := mul_min_of_nonneg (g.β * exp ((i : ℝ) * g.η)) (s / S.f i) hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at key
    split_ifs <;> (try rw [← key]) <;> ring
  · let F m : ℝ := (S.f i - m : ℕ)
    rw [show (S.f i : ℝ) = F 0 - F n by simp [F, Nat.sub_eq_zero_of_le (hf i)],
      ← sum_range_sub' F, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    dsimp [F]
    by_cases hm : m + 1 < S.f i
    · simp [S.φ_one i (by omega : 2 ≤ S.f i), show m < S.f i by omega]
      field_simp
    · have h0 : S.f i - (m + 1) = 0 := by omega
      by_cases h : m < S.f i
      · simp [h, h0]
        field_simp
      · simp [h, h0, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

end StepBoxIntegral

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} (S : DigitFiltrationSynthesis.FiltrationMatrixInput D)

/-- Constructs the prime-power digit filtration obtained by shearing coordinate i by an integer multiple of coordinate j. -/
def shearedDigitFiltration (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.assembleDigitBox S n b fun ω α ↦ shearResidueTuple E i j (s : ZMod (p ^ n)) α ω

/-- Extends an integer-indexed filtration family to the projective line over ZMod p by sending infinity to zero. -/
def extendFamilyToOnePoint (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v ↦ x (v.val : ℤ)

/-- Computes the Fano-based error term in the prime-fiber projective convolution estimate. -/
def projectiveFanoErrorTerm (exclSet T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * exclSet ^ 2 * T ^ 4 * (1 + k ^ 2 * fanoBound (8 * card * τ) (3 * T ^ 2))

namespace ProfileShiftEnergy

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open Cone in
theorem profileShift_bounds_and_mul_gap (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (uniformDigitTransfer k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (uniformDigitTransfer k a c m μ : ℝ) ≤ hi / k ∧
      (uniformDigitTransfer k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by simp_all
  by_cases h : a m μ = c m μ
  · simpa [uniformDigitTransfer, h] using div_nonneg (hlo.le.trans hlh) hk'.le
  obtain ⟨⟨h1, h2⟩, hh, -⟩ := profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))
  rw [mul_div_assoc] at hh
  have hm := (hlo.trans_le h1).le
  simp [uniformDigitTransfer, h, Real.coe_toNNReal _ hm]
  exact ⟨by linarith [div_nonneg hm hk'.le], div_le_div_of_nonneg_right h2 hk'.le⟩

open Cone in
/-- Shows that shifting an interlaced digit-profile pair by the balanced step preserves bounded decreasing profiles. -/
theorem isBoundedDecreasing_profileShift_pair (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    IsBoundedDecreasingDigitProfile n (a - uniformDigitTransfer k a c) ∧ IsBoundedDecreasingDigitProfile n (c + uniformDigitTransfer k a c) := by
  have htc m μ := mod_cast (profileShift_bounds_and_mul_gap hk hlo hlh profile_gap_bounds m μ).1
  have hT m : Measurable (uniformDigitTransfer k a c m) :=
    .ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const (measurable_real_toNNReal.div_const _)
  obtain ⟨B, hB⟩ := ha.2.1
  exact ⟨⟨fun m ↦ (ha.1 m).sub (hT m), ⟨B, fun m μ ↦ tsub_le_self.trans (hB m μ)⟩,
      fun m μ ↦ tsub_le_self.trans ((hac m μ).2.trans (le_tsub_of_add_le_left (htc m μ))),
      fun m hm ↦ by simp [ha.2.2.2 m hm]⟩,
    ⟨fun m ↦ (hc.1 m).add (hT m), ⟨B, fun m μ ↦ (add_comm _ _).trans_le ((htc m μ).trans (hB m μ))⟩,
      fun m μ ↦ ((add_comm _ _).trans_le (htc (m + 1) μ)).trans ((hac m μ).2.trans le_self_add),
      fun m hm ↦ by ext μ; simp [uniformDigitTransfer, ha.2.2.2 m hm, hc.2.2.2 m hm]⟩⟩

open Cone.FourierProfileStability DigitFiltrationSynthesis Cone Set in
theorem shift_energy_le_of_mismatch (hW : HasExplicitDigitIntervalCriteria) (hk : 0 < k) (hlo : 0 < lo) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    limitTowerPairing p n a a + limitTowerPairing p n c c - 2 / k * restrictedProfileDiffSum p n a c ≤
      limitTowerPairing p n (a - uniformDigitTransfer k a c) (a - uniformDigitTransfer k a c) +
        limitTowerPairing p n (c + uniformDigitTransfer k a c) (c + uniformDigitTransfer k a c) := open Finset DigitProfilePairing in by
  have gap m μ h := (profile_gap_bounds m μ h).imp (fun h ↦ And.intro h.1 (h.2.trans (le_max_right lo hi))) id
  have key := profileShift_bounds_and_mul_gap hk hlo (le_max_left lo hi) gap
  obtain ⟨hu, hl⟩ := isBoundedDecreasing_profileShift_pair hk hlo (le_max_left lo hi) ha hc hac gap
  unfold limitTowerPairing restrictedProfileDiffSum
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun m _ ↦ ?_
  let r := restrictToDigitInterval p
  let t := uniformDigitTransfer k a c
  have ht μ : t m μ + c m μ ≤ a m μ := mod_cast (key m μ).1
  have I {f} (hf : IsBoundedDecreasingDigitProfile n f) :=
    let w := (digit_weight_restrict_profile (p := p) hf m).1
    integrable_mul_of_flat_rep w w
  let F μ := (r (t m) μ : ℝ) * r (a m - c m) μ
  have et : a m - (a - t) m = t m := funext fun μ ↦ tsub_tsub_cancel_of_le (le_self_add.trans (ht μ))
  have It : Integrable F (logDigitMeasure p) := by
    dsimp only [F]
    rw [← et]
    exact integrable_mul_of_flat_rep (digit_weight_restrict_profile_sub ha hu m).1
      (digit_weight_restrict_profile_sub ha hc m).1
  have e : 2 / k * ∫ μ in openDigitInterval p, ((a m μ : ℝ) - c m μ) =
      ∫ μ, 2 * F μ ∂logDigitMeasure p := by
    rw [← integral_const_mul, hW.1 p, DigitWeightTrim.integral_logDigitMeasure_eq_Ico,
      ← restrict_Ioo_eq_restrict_Ico]
    refine setIntegral_congr_fun measurableSet_Ioo fun μ h ↦ ?_
    simp only [F, r, t, restrictToDigitInterval, openDigitInterval, indicator_of_mem h, Pi.sub_apply, NNReal.coe_sub (hac m μ).1]
    rw [(key m μ).2.2]
    field_simp [ne_of_gt (one_pos.trans h.1)]
  simp only [digitWeightPairing, e, ← integral_add (I ha) (I hc), ← integral_add (I hu) (I hl)]
  have I0 := (I ha).fun_add (I hc)
  have I2 := It.const_mul 2
  rw [← integral_sub I0 I2]
  refine integral_mono (I0.sub I2) ((I hu).add (I hl)) fun μ ↦ ?_
  by_cases h : μ ∈ openDigitInterval p
  · simp only [F, r, restrictToDigitInterval, indicator_of_mem h, Pi.sub_apply, Pi.add_apply,
      NNReal.coe_sub (hac m μ).1, NNReal.coe_sub (le_self_add.trans (ht μ)), NNReal.coe_add, t]
    nlinarith
  · simp [F, r, restrictToDigitInterval, h]

theorem profile_dist_sq_le_of_pointwise_bound {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.submoduleDimensionGap p n f g ≤ n * (C ^ 2 * Real.log p) := by
  apply (Cone.FourierProfileStability.profile_dist_sq_le_of_pointwise_bound (k := C / 2) one_pos le_rfl fun m μ _ ↦ by simp_all).trans_eq
  rw [ProjectiveNodeScores.log_digit_measure_real_univ]
  ring

end ProfileShiftEnergy

theorem restrictToDigitInterval_eq_self_of_support (hW : HasExplicitDigitIntervalCriteria) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictToDigitInterval p γ = γ :=
  restrictToDigitInterval_eq_self hW le_rfl hs

theorem integral_logDigitMeasure_eq_setIntegral {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂DigitFiltrations.logDigitMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ :=
  DigitWeightTrim.integral_logDigitMeasure_eq_Ico g

open Set in
theorem setIntegral_Ico_inv_mul_eq_Ioi_div {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Ioi (0 : ℝ), f μ / μ := log_interval_integral hf

open Finset in
/-- Identifies the prime-local quadratic and linear profile integrals with their global counterparts under support bounds. -/
theorem localProfileNorms_eq_globalProfileNorms (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumConeSelfPairing p n b = sumLogSelfPairing n b ∧ sumConeTotalValuation p n b = sumLogTotalValuation n b :=
  ⟨sum_congr rfl fun α _ ↦ coneDigitPairing_eq_logProfilePairing hW le_rfl (hs α) (hs α),
    sum_congr rfl fun α _ ↦ sum_congr rfl fun m _ ↦ by
      rw [restrictToDigitInterval_eq_self hW le_rfl (hs α m)]
      exact integral_logDigitMeasure_eq_div fun μ h ↦ hs α m μ (by simp_all)⟩

theorem localGapIntegral_eq_globalGapIntegral (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hasValuationTableEntry_of_over : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictedProfileDiffSum p n a c = profileDiffIntegralSum n a c :=
  Finset.sum_congr rfl fun m _ ↦ by
    rw [hW.1 p]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun μ h ↦ one_pos.trans h.1) fun μ h ↦ ?_).symm
    grind

/-- Verifies boundedness, monotonicity, and support bounds for a nonnegatively rescaled digit-profile family. -/
theorem scaled_profile_family_bounds {g : IsScaledIntegral} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (hDeterminedOnWitnessBlock : ∀ α, g.IsLogGridStepProfile (a α)) (hFirstConstraint : ∀ α m μ, a α m μ ≤ 1) {MatchesOrbitActivity suppCut : ℝ} (hWitnessEstimate : 0 ≤ MatchesOrbitActivity)
    (hOneLeScale : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < suppCut) :
    (∀ α, IsBoundedDecreasingDigitProfile n ((MatchesOrbitActivity.toNNReal • a) α)) ∧ (∀ α m μ, ((MatchesOrbitActivity.toNNReal • a) α m μ : ℝ) ≤ MatchesOrbitActivity) ∧
      ∀ α m μ, (MatchesOrbitActivity.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < suppCut := by
  refine ⟨fun α ↦ ?_, fun α m μ ↦ ?_, fun α m μ hSideCondition ↦ ?_⟩
  · exact Cone.bounded_decreasing_profile_smul (ha α) _
  · exact (NNReal.coe_le_coe.2 (mul_le_of_le_one_right zero_le (hFirstConstraint α m μ))).trans (Real.coe_toNNReal _ hWitnessEstimate).le
  · obtain ⟨i, hi, hstart, hstop⟩ : ∃ i < g.K, μ ∈ g.encodedInput i := by
      by_contra! h
      exact hSideCondition (by simp [(hDeterminedOnWitnessBlock α).2 m μ h])
    have := g.log_step_pos
    have := g.base_scale_pos
    refine ⟨(one_le_mul_of_one_le_of_one_le hOneLeScale (Real.one_le_exp (by positivity))).trans_lt hstart,
      hstop.trans_lt (lt_of_le_of_lt ?_ hK)⟩
    gcongr
    exact_mod_cast hi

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
  refine ⟨fun m μ ↦ ⟨mul_le_mul_of_nonneg_left (hint m μ).1 zero_le, mul_le_mul_of_nonneg_left (hint m μ).2 zero_le⟩,
    fun m μ h ↦ ?_, fun m μ h ↦ ?_⟩
  all_goals
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hWitnessEstimate.le, ← mul_sub] at h ⊢
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := profile_gap_bounds m μ (right_ne_zero_of_mul h)
    have := (div_le_div_of_nonneg_right (by linarith : 2 * μ ≤ 2 * hi) (Nat.cast_nonneg k)).trans (hCastUpper.trans h1)
    first | exact ⟨⟨hlo, hhi⟩, this, h2⟩ | grind

namespace FourierKernelPairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {σ₁ : Type} [Fintype σ₁] [DecidableEq σ₁]

theorem radialNorm_fourierKernel_eq_lift {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : radialNorm (realPlaceFourierKernel p N z r) = radialNorm (Cone.primePointComplexFourierKernel N z) := by
  rw [← Cone.prime_point_complex_kernel_eval, CompletedFamilyFiltration.norm_completed_filtration_eval]

open Classical Function Finset Cone in
/-- Adds the squared entropy of an independent uniform variable when adjoining it to an inserted projective node. -/
theorem radialNorm_sq_lift_insert_indep_pair {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ} {Z₀ : DigitSampleSpace → Θ}
    (hT : Loc T) (hEventualFamilyBound : IsLocallyUniform R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, IsFixedOverVariable Z₀ (z v))
    (hTransportedInputIndependent : IsDeterminedBy T Z₀) (t : ℝ≥0) :
    radialNorm (primePointComplexFourierKernel (insert w N) (update z w (t • kernelPartitionFiltration W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      radialNorm (primePointComplexFourierKernel (insert w N) (update z w (t • kernelPartitionFiltration W (commonRefinement T R)))) ^ 2 := by
  rw [← radialNorm_fourierKernel_eq_lift _ _ w, ← radialNorm_fourierKernel_eq_lift _ _ w]
  unfold realPlaceFourierKernel
  let e := primePointEmbedding (K := PrimeFieldClosure p) p
  have he u v (hv : v ∈ insert (e w) (N.map e)) :
      update z w u (invFun e v) = update (z ∘ invFun e) (e w) u v := by
    rw [← map_insert] at hv
    obtain ⟨v, _, rfl⟩ := mem_map.1 hv
    simp [e, update_apply]
  rw [map_insert, projective_conv_congr_nodes p _ _ _ _ (he _), projective_conv_congr_nodes p _ _ _ _ (he _),
    ← (radialNorm_sq_projConv_insert_indep p (N.map e) (z ∘ invFun e) (by simpa [e]) hT hEventualFamilyBound hi
      (fun v hv ↦ by obtain ⟨u, hu, rfl⟩ := mem_map.1 hv; simpa [e, Function.comp_def] using hfix u hu)
      hTransportedInputIndependent t (e w)),
    (partition_joint_eq_box_of_indep hTR).1, smul_box_distrib]

omit [W.IsDense] in
theorem fixed_by_stabilizer_mono {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') {y : W.M.F} (hy : IsFixedOverVariable Z y) :
    IsFixedOverVariable Z' y :=
  fun g hg ↦ hy g (funext fun ω ↦ h _ _ (congrFun hg ω))

/-- Replaces coordinate c of a vector-valued random variable by zero and pairs it with an auxiliary variable. -/
def zeroedCoordWithAux {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) : DigitSampleSpace → (σ₁ → G) × Θ :=
  fun ω ↦ ((fun b' ↦ if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_coord_zeroedRest {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : DigitSampleSpace → σ₁ → G} {Z₁ : DigitSampleSpace → Θ}
    (h : IsLocallyUniform (commonRefinement e Z₁)) (c : σ₁) : Indep (fun ω ↦ e ω c) (zeroedCoordWithAux e Z₁ c) := by
  classical
  refine (locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv h (((Equiv.funSplitAt c G).prodCongr (Equiv.refl Θ)).trans (Equiv.prodAssoc _ _ _)))).2.2.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' ho ↦ ?_
  simp at ho
  simp [zeroedCoordWithAux]
  refine ⟨funext fun b' ↦ ?_, ho.2⟩
  split_ifs with hb
  · rfl
  · exact congrFun ho.1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem coord_zeroedRest_factors_iff {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) :
    IsDeterminedBy (commonRefinement (fun ω ↦ e ω c) (zeroedCoordWithAux e Z₁ c)) (commonRefinement e Z₁) ∧
      IsDeterminedBy (commonRefinement e Z₁) (commonRefinement (fun ω ↦ e ω c) (zeroedCoordWithAux e Z₁ c)) := by
  classical
  refine ⟨fun ω ω' ho ↦ ?_, fun ω ω' ho ↦ ?_⟩ <;> simp only [zeroedCoordWithAux, Prod.mk.injEq] at ho ⊢
  · simp_all
  · refine ⟨funext fun b' ↦ ?_, ho.2.2⟩
    have := congrFun ho.2.1 b'
    by_cases hb : b' = c <;> simp_all

end FourierKernelPairing

theorem ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice (w : ShuktaAnalyticData) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h) n a fun ω α ↦ E α ω) := by
  simp [ShuktaAnalyticData.assembleDigitBox, ShuktaAnalyticData.specialFiberDigitFiltration, h, Cone.assembleDigitBox, level_slice_finset_box_sum]

open Cone in
/-- Shows that reindexing coordinates by an equivalence leaves the multi-coordinate digit filtration unchanged. -/
theorem Cone.multi_filtration_reindex_equiv {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {F : DigitSampleSpace → κ → ZMod (p ^ n)} (hF : IsLocallyUniform F) :
    assembleDigitBox S n (fun i ↦ a (e i)) (fun ω i ↦ F ω (e i)) = assembleDigitBox S n a F := by
  have hU := locally_uniform_pi_iff.1 hF
  let x k := assemblePrimePowerDigitFiltration S n (a k) fun ω ↦ F ω k
  obtain ⟨𝒦, flat, hmem, -⟩ := exists_flat_cone_of_indep_family hU.2 fun k ↦
    let r := prime_power_digit_replication_family S (ha k)
    ⟨r.replication_bound _ (hU.1 k), r.eqv.idempotent_fixes_image (hU.1 k)⟩
  simpa [assembleDigitBox, x] using (flat.finset_box_map_embedding e.toEmbedding
    (t := Finset.univ) (u := x) fun i _ ↦ hmem _).symm

open Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrationSynthesis ShuktaAnalysis.Cone
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

open Function in
theorem uniform_sheared_coords {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (s : ZMod m) : IsLocallyUniform fun ω α ↦ shearResidueTuple E i j s α ω := by
  simpa [shearResidueTuple, update_apply, ite_apply] using
    PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears.joint_uniform_add_left hE hij isUnit_one s

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Bounds the distance between two sheared digit filtrations via the Fano binary-entropy error bound. -/
theorem dist_shearedDigitFiltration_le_fano {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) {ϱ : ℝ≥0}
    (hShiftNonneg : ∀ α, ∀ μ ∈ openDigitInterval p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (hCombinedModel : IsLocallyUniform fun ω α ↦ E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, uniformEventProb (fun ω ↦ shearResidueTuple E i j s α ω ≠ shearResidueTuple E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (shearedDigitFiltration S n b E i j s) (shearedDigitFiltration S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * fanoBound ε (n * Real.log p)) := open Finset Real in by
  let s' := (s : ZMod (p ^ n))
  have h1 := uniform_sheared_coords hij hE s'
  have h2 := uniform_sheared_coords hij hCombinedModel s'
  refine (dist_digit_box_le_sqrt_entropy S hb hShiftNonneg h1 h2).trans ?_
  gcongr
  rw [fanoBound, ← sqrt_mul (Nat.cast_nonneg _)]
  apply sqrt_le_sqrt
  let f ω α := shearResidueTuple E i j s' α ω - shearResidueTuple E'' i j s' α ω
  have hloc α : Loc fun ω ↦ f ω α := (h1.1.commonRefinement h2.1).comp fun x ↦ x.1 α - x.2 α
  let B := binEntropy ε + ε * (n * log p)
  have hf α : H (fun ω ↦ f ω α) ≤ B := by
    have hq : uniformEventProb (fun ω ↦ f ω α ≠ 0) ≤ ε := by simpa [f, sub_eq_zero] using h s' α
    refine (entropy_le_of_prob_ne_constant (hloc α) 0).trans ?_
    dsimp only [B]
    rw [ZMod.card, Nat.cast_pow, log_pow]
    gcongr
    exact binEntropy_strictMonoOn.monotoneOn ⟨by simp [uniformEventProb], by linarith⟩ ⟨hε, by linarith⟩ hq
  have key (s : Finset σ) : H (fun ω (x : s) ↦ f ω x) ≤ ∑ _ ∈ s, B := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty, H]
      rw [finsum_eq_zero_of_forall_eq_zero]
      intro x
      have h : ∀ ω, (fun t : (∅ : Finset σ) ↦ f ω t) = x := fun _ ↦ Subsingleton.elim _ _
      simp [h, uniformEventProb]
    | insert a s ha ih =>
      have hs := Loc.indexedSubspaceProduct fun x : s ↦ hloc x
      rw [sum_insert ha]
      refine (entropy_le_of_fiber_imp ((hloc a).commonRefinement hs) fun ω ω' h ↦ funext fun ⟨x, hx⟩ ↦ ?_).trans
        ((entropy_pair_le_add (hloc a) hs).trans (add_le_add (hf a) ih))
      rcases mem_insert.1 hx with rfl | hx'
      · simp_all
      · exact congrFun (congrArg Prod.snd h) ⟨x, hx'⟩
  refine (entropy_le_of_fiber_imp (Loc.indexedSubspaceProduct fun x : (univ : Finset σ) ↦ hloc x)
    fun ω ω' h ↦ funext fun α ↦ congrFun h ⟨α, mem_univ α⟩).trans ((key univ).trans_eq ?_)
  simp [B, nsmul_eq_mul, ← mul_add]

open ProjectiveDigit Finset in
/-- Bounds the difference of squared radial norms of two Fourier kernels by pairwise distances and norm sums. -/
theorem fourierKernel_norm_sq_sub_le {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N z r) ^ 2 - radialNorm (realPlaceFourierKernel p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (radialNorm (z v) + radialNorm (z' v)) := by
  have hn (y : OnePoint (ZMod p) → M.F) : radialNorm (realPlaceFourierKernel p N y r) ≤ ∑ v ∈ N, radialNorm (y v) := by
    simpa [fiber_zero_family, radialNorm] using dist_fiber_le_sum_dist N r (z' := fun _ ↦ 0)
  have hdiff := (le_abs_self _).trans ((abs_dist_sub_le (realPlaceFourierKernel p N z r)
    (realPlaceFourierKernel p N z' r) 0).trans (dist_fiber_le_sum_dist N r))
  rw [sum_add_distrib, sq_sub_sq, mul_comm (_ + _)]
  exact mul_le_mul hdiff (add_le_add (hn _) (hn _)) (add_nonneg dist_nonneg dist_nonneg) (by positivity)

open Shukta.MetricCone

theorem digit_family_reduction_compat {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  ScalarCarryProb.uniformEventProb_mono_of_imp h

namespace BinEntropyHelpers

open Real in
/-- Upper-bounds the binary entropy of x in [0, 1) by 2 * sqrt(x) + x. -/
theorem binEntropy_le_two_sqrt_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    binEntropy x ≤ 2 * sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · aesop
  have h1x : 0 < 1 - x := by linarith
  have hA := one_sub_inv_le_log_of_pos (sqrt_pos.2 hx)
  rw [log_sqrt h0] at hA
  have e : x * (sqrt x)⁻¹ = sqrt x := by
    grind
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold negMulLog
  nlinarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h1x) h1x.le, mul_inv_cancel₀ h1x.ne']

end BinEntropyHelpers

/-- The scale data imply a digit base of at least seven, its logarithm at least one, and the digit length bounded by the scale. -/
theorem DigitApproximationScales.digit_base_log_and_length_bounds (sc : DigitApproximationScales) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := open Real in by
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (by
    rw [sc.ω.prime_weights_sum_one]
    simp)
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) (sc.has_bounded_filtration_support P hP).2
  have hl : 1 ≤ log sc.Y := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  exact ⟨h7, hl, by nlinarith [sc.depth_mul_log_endpoint_le]⟩

theorem sum_prime_filter_Iic_eq_Ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := rfl

end ShuktaAnalysis
open scoped NNReal BigOperators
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

open Finset in
/-- A weighted sum of step slope pairings has an explicit lower bound with a loss controlled by the reciprocal node count. -/
theorem weighted_step_slope_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    let K := normalizedStepFourierKernel S n N U m E₁ E₂
    let z := projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂
    let c := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)
    let d := (N.card : ℝ)⁻¹
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - d) * c - (1 - 2 * d) * c ≤
      ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ v • z v) K - K.degreeDefect := open CompletedFamilyFiltration FractionalStepPairings in by
  dsimp only [projectiveStepFiltration]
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

/-- The defect of the normalized step kernel is bounded by the set-weight self-pairing times one minus twice the reciprocal node count. -/
theorem normalized_step_kernel_defect_le (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : (normalizedStepFourierKernel S n N U m E₁ E₂).degreeDefect ≤ (1 - 2 * (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := open CompletedFamilyFiltration in by
  simpa [completed_filtration_pairing_zero] using
    neg_le_neg (weighted_step_slope_sum_lower_bound S hW hU hUI hm hk hE 0 (by simp))

private theorem step_pairing_components {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    {m j : ℕ} (hj : m ≤ j) {t : ℝ≥0} {f g : ℕ → ℝ → ℝ≥0}
    (bg : IsBoundedDecreasingDigitProfile n g) (hfg : t • buildLocalModel j (restrictedIdentityWeight U) + g = f) :
    let T (f : ℕ → ℝ → ℝ≥0) i := digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictedIdentityWeight U)
    let k := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)
    (∑ i ∈ Finset.range m, T f i) = (∑ i ∈ Finset.range m, T g i) + m * (t * k) ∧
      T f m = T g m + ↑(if m < j then t else 0) * k := open Finset in by
  dsimp
  have peel i := pairing_restrict_of_set_weight_add hU hUI (bg.1 i) ⟨_, bg.2.1.choose_spec i⟩
    (if i < j then t else 0) (f := f i) (by simp [← hfg, buildLocalModel, ite_smul])
  refine ⟨?_, peel m⟩
  rw [sum_congr rfl (fun i hi ↦ (peel i).trans (by rw [ite_eq_left ((mem_range.mp hi).trans_le hj)])),
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

open Finset Function Nat Nat in
/-- The Fourier profile assembly paired with a split step is bounded by the corresponding aggregate slope pairing under the normalized gap and independence conditions. -/
theorem fourier_profile_pairing_le_kernel_slope (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < scaledDiagonalScore N (a - c) m μ) {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) s :
    conePairing (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s)
             (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ projectiveDigitPair S n (a (invFun (primePointEmbedding p) v))
        (c (invFun (primePointEmbedding p) v)) E₁ E₂ (invFun (primePointEmbedding p) v) ⊞₂
          y (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (normalizedStepFourierKernel S n N U m E₁ E₂) := open CompletedFamilyFiltration FractionalStepPairings in by
  classical
  simp [divisorDegree, sum_map]
  let w := restrictedIdentityWeight U
  let k := digitWeightPairing p w w
  let T (f : ℕ → _) i := digitWeightPairing p (restrictToDigitInterval p (f i)) w
  let F f := ∑ i ∈ range m, T f i
  let d := (N.card : ℝ)⁻¹
  let Q f g := F f + F g + d * T f m + (1 - d) * T g m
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
      Q (a v) (c v) - (2 * m + d) * t v * k ≤ J v (P (a v) (c v) v ⊞₂ y v) from by
    obtain ⟨ha', hc', hca, has, hcs⟩ := extract_step_from_profile_pair hU hUI hm (ha v) (hc v) (hac v) (hω v hv)
    set a' := a v - t v • u
    set c' := c v - t v • l
    have bd {j} (hj : j ≤ n) := bounded_decreasing_scaled_set_step hU hUI hj (min_le_right (ω v) 1)
    have hx := projective_digit_pair_add S (bd hm) ha' (bd hm.le) hc' hE v
    rw [has, hcs, projective_assembly_scale_both S bu bl (t v) hE] at hx
    have hy0 : 0 ≤ conePairing (constantLift _ (y v)) K := by
      have h := mean (y v)
      rwa [sum_eq_zero (fun j _ ↦ ?_), mul_zero] at h
      have hfix := projective_assembly_replication_and_fix S bu bl hE j
      rw [cone_pairing_comm]
      exact pairing_eq_zero_of_indep integerNodeProjectiveConv hfix.1 hfix.2 (hy v hv)
    obtain ⟨pa, qa⟩ := step_pairing_components hU hUI (le_succ m) ha' has
    obtain ⟨pc, qc⟩ := step_pairing_components hU hUI le_rfl hc' hcs
    have hmean := mean (P a' c' v)
    rw [← add_sum_erase _ _ hv,
      pairing_projective_digit_pair_same S ha' bu hc' bl hca hlu hE v,
      sum_congr rfl (fun j hj ↦ pairing_projective_digit_pair_cross S ha' bu hc' bl hca hlu hE
        (ne_of_mem_erase hj).symm)] at hmean
    simp [cut _ 1 su, cut _ 0 sl, nsmul_eq_mul, card_erase_of_mem hv, cast_sub (by omega : 1 ≤ N.card)] at hmean
    simp only [Q, F, T, w, pa, pc, qa, qc, lt_succ_self, lt_self_iff_false, ↓reduceIte,
      NNReal.coe_zero, zero_mul, add_zero]
    have h2 := slope_pairing_add_le_box K (e v) (t v • P u l v) (P a' c' v)
    rw [← hx] at h2
    dsimp only [d, F, T, w, J] at hmean ⊢
    linear_combination (norm := field_simp) hmean + h2 + hy0 +
      slope_pairing_add_le_box K (e v) (P (a v) (c v) v) (y v)
    linarith
  have hi := inv_projective_card_le_one hk
  have us := upper_split_profile_cutoff_coeff (U := U) m (↑N.card)⁻¹
  have ls := lower_split_profile_cutoff_coeff (U := U) m (↑N.card)⁻¹
  rw [pairing_projective_digit_pair_same S (upper_fourier_profile_bounded_decreasing hW ha hc hac)
    (bounded_decreasing_of_cutoff_coeffs hU hUI hm _ tsub_le_self us)
    (lower_fourier_profile_bounded_decreasing hW ha hc hac)
    (bounded_decreasing_of_cutoff_coeffs hU hUI hm _ hi ls)
    (fun i μ hin ↦ (fourier_profiles_interleave hW ha hc hac i μ hin).1)
    (fun i μ _ ↦ cutoff_profile_le_of_coeff_le ls us le_rfl (inv_card_le_complement_of_three_le hk) i μ)
    hE s, cut _ _ us, cut _ _ ls, NNReal.coe_sub hi]
  push_cast
  have bands := fourier_profiles_pairing_add_eq_sum (N := N) hW hU hUI ha hc hac
  have hf := sum_congr (s₁ := range m) rfl fun i _ ↦ bands i
  rw [sum_comm] at hf
  have hm' := bands m
  simp [Q, add_mul, sum_add_distrib, ← mul_sum, ← sum_mul] at hs hf hm'
  have hw := weighted_step_slope_sum_lower_bound S hW hU hUI hm hk hE t (fun _ _ ↦ min_le_right _ _)
  dsimp only [projectiveStepFiltration] at hw
  linear_combination hs + hf + (1 / 2) * hm' +
    (1 / 2 - d) * fourier_gap_pairing_eq_clipped_sum hU hUI ha hc hac ω hω hg + hw

end ShuktaAnalysis.Cone
open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Cone.ProfileStepRemoval
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem set_step_profile_of_digit_criteria (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j}
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) := by
  simpa using DigitProfileExtraction.bounded_decreasing_scaled_set_step hU hUI hj le_rfl

open DigitProfileExtraction in
private theorem step_remainders {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i μ, μ ∈ openDigitInterval p → c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    let u := θ • buildLocalModel (m + 1) (restrictedIdentityWeight U)
    let l := θ • buildLocalModel m (restrictedIdentityWeight U)
    IsBoundedDecreasingDigitProfile n (a - u) ∧ IsBoundedDecreasingDigitProfile n (c - l) ∧
      u + (a - u) = a ∧ l + (c - l) = c ∧
      (∀ i μ, μ ∈ openDigitInterval p → (c - l) i μ ≤ (a - u) i μ) := by
  have key μ (hμ : μ ∈ U) : c m μ + θ * μ.toNNReal ≤ a m μ := by
    grw [h μ hμ, add_tsub_cancel_of_le (hac m μ (hUI hμ)).1]
  obtain ⟨A, ha'⟩ := bounded_decreasing_profile_sub_const ha hU θ (m + 1)
    (fun i hi μ hμ ↦ by
      obtain rfl := Nat.succ.inj hi
      exact (add_le_add_left (hac i μ (hUI hμ)).2 _).trans (key μ hμ))
  obtain ⟨C, hc'⟩ := bounded_decreasing_profile_sub_const hc hU θ m
    (fun i hi μ hμ ↦ (key μ hμ).trans (hi ▸ (hac i μ (hUI hμ)).2))
  refine ⟨A, C, ha', hc', fun i μ hμ ↦ ?_⟩
  have hi := (hac i μ hμ).1
  simp only [Pi.sub_apply, scaled_step_set_weight_apply]
  by_cases e : i = m
  · subst i
    by_cases hμU : μ ∈ U
    · simpa [restrictedIdentityWeight, hμU] using le_tsub_of_add_le_right (key μ hμU)
    simpa [restrictedIdentityWeight, hμU]
  split_ifs <;> first | exact tsub_le_tsub_right hi _ | omega

open Set in
theorem restrict_scaled_set_weight_eq_self {U} (hUI : U ⊆ openDigitInterval p) (t : ℝ≥0) : restrictToDigitInterval p (t • restrictedIdentityWeight U) = t • restrictedIdentityWeight U := open FractionalStepPairings in by
  rw [restrict_digit_interval_smul, restrict_set_digit_weight_of_subset hUI]

theorem digit_pairing_right_zero_eq f : digitWeightPairing p f 0 = 0 := FlatWindowPairing.digit_weight_pairing_right_zero f

theorem restrict_digit_interval_zero : restrictToDigitInterval p 0 = 0 := by
  simp [restrictToDigitInterval]

theorem digit_weight_pairing_symm f g : digitWeightPairing p f g = digitWeightPairing p g f := ProjectiveProfileDecomposition.digit_weight_pairing_symm f g

open Matrix Fin in
theorem IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') : IsLocallyUniform (commonRefinement L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

open Finset CompletedFamilyFiltration Function in
/-- Outside the kernel's node set, the slope pairing against a scaled test bounds the corresponding scaled squared norm of the normalized step kernel. -/
theorem step_norm_sq_mul_le_off_point_slope (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v} (statusFlagWeight : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * radialNorm (normalizedStepFourierKernel S n N U m E₁ E₂) ^ 2 ≤
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  rcases eq_or_ne θ 0 with rfl | hne
  · simp [completed_filtration_pairing_zero]
  let e := primePointEmbedding (K := PrimeFieldClosure p) p
  let z := projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂
  let K := normalizedStepFourierKernel S n N U m E₁ E₂
  let H := primePointComplexFourierKernel N z
  let d : ℝ≥0 := N.card
  have hd : d ≠ 0 := by positivity
  have hc : (N.card : ℝ) - 2 ≤ ↑(d / θ) := by
    push_cast [d]
    exact (sub_le_self _ (by norm_num)).trans (le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ))
  have h := div_support_inner_le_off_point_pairing p (N.map e) (z ∘ invFun e)
    (by simpa using hk.trans' (by decide : 2 ≤ 3)) (by rwa [mem_map'])
    (d / θ) (by simpa using hc) (div_ne_zero hd hne) K
  change conePairing H K / (↑(d / θ) : ℝ) ≤ asymptoticJetPairing (e v) _ K at h
  rw [show projectiveConv p (N.map e) (z ∘ invFun e) (e v) = _ from
      real_kernel_step_eq_of_measurable_set S hW hU hUI hm hk hE v,
    smul_smul, inv_div, div_mul_cancel₀ _ hd] at h
  refine (le_of_eq ?_).trans h
  change (θ : ℝ) * radialNorm (d⁻¹ • H) ^ 2 = conePairing H (d⁻¹ • H) / _
  rw [radial_norm_smul, cone_pairing_smul_right, cone_pairing_self]
  push_cast
  grind

open Real IsLocallyUniform in
/-- The distance between a split assembly and the unmodified step is bounded by twice the reciprocal node count times the set-weight norm. -/
theorem dist_split_assembly_le_step_error (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    dist (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := open FractionalStepPairings DigitProfilePairing in by
  have he := inv_card_le_complement_of_three_le hk
  have h := is_supported_digit_weight_of_set hU hUI
  rw [split_set_assembly_eq_fractional_step S U (he.trans tsub_le_self)]
  rw [← show fractionalProjectiveStep S n m 0 (restrictedIdentityWeight U) E₁ E₂ v =
    projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U))
      (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v by simp [fractionalProjectiveStep]]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).1
  have hp := digit_weight_pairing_nonneg (p := p) (restrictedIdentityWeight U) (restrictedIdentityWeight U)
  simp [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, fractional_step_pairing_eq S h h hm,
    hE, he, NNReal.coe_sub (he.trans tsub_le_self), mul_pow, Real.sq_sqrt hp]
  rw [← inv_pow]
  nlinarith [mul_nonneg (sq_nonneg (N.card : ℝ)⁻¹) hp]

open Set IsLocallyUniform in
theorem extract_step_from_profile_pair (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L' =
      θ • projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v ⊞₂
        (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
          assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L') := by
  have h := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hb := set_step_profile_of_digit_criteria hW hU hUI hm
  have he := set_step_profile_of_digit_criteria hW hU hUI hm.le
  obtain ⟨ha', hc', hA, hC, -⟩ := step_remainders hU hUI ha hc hac hScaledDigitWeightLeGap
  have hu := bounded_decreasing_profile_smul hb θ
  have hl := bounded_decreasing_profile_smul he θ
  conv_lhs =>
    rw [← hA, ← hC, assemble_prime_power_add S hu ha' h.joint_uniform_fst,
      assemble_prime_power_add S hl hc' h.snd]
  obtain ⟨_, flat, left, right⟩ := Order.weighted_basis_pair_mem_of_unit_pairs S h
  rw [paired_assembly_eq_box_of_adapted_basis S hb he (by
    simp [buildLocalModel]
    bound) hE hF, smul_box_distrib, ← assemble_prime_power_smul S hb θ h.joint_uniform_fst, ← assemble_prime_power_smul S he θ h.snd]
  exact FiniteDigitModels.IsFlatSubcone.flat_box_interchange flat
    (left _ (prime_power_assembly_mem_cone S hu)) (left _ (prime_power_assembly_mem_cone S ha'))
    (right _ (prime_power_assembly_mem_cone S hl)) (right _ (prime_power_assembly_mem_cone S hc'))

open Finset NNReal in
/-- The pairing of the step remainders with an off-point step is bounded below by crossed profile valuations less the cost of step removal. -/
theorem step_removed_pairing_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w} (hw : w ≠ v) :
    limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) - 2 * θ * m * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ≤
      conePairing (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
               assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := open FractionalStepPairings DigitProfileExtraction DigitProfilePairing in by
  let wU := restrictedIdentityWeight U
  have bd {j} (hj : j ≤ n) := set_step_profile_of_digit_criteria hW hU hUI hj
  have hint i μ (_ : μ ∈ openDigitInterval p) :
      buildLocalModel m wU i μ ≤ buildLocalModel (m + 1) wU i μ ∧
      buildLocalModel (m + 1) wU (i + 1) μ ≤ buildLocalModel m wU i μ := by
    simp only [buildLocalModel]; bound
  obtain ⟨ha', hc', hA, hC, hca⟩ := step_remainders hU hUI ha hc hac hScaledDigitWeightLeGap
  refine le_trans ?_ (pairing_eq_of_distinct_adapted_points S ha' hc' (bd hm) (bd hm.le) hca hint hE hF hw).ge
  rw [← profile_pairing_swap_eq_add_overlap ha' hc' (bd hm) (bd hm.le) hca (fun i μ hin ↦ (hint i μ hin).1)]
  simp only [profile_pairing_fractional_cutoff_eq hUI hm _ 0 (step_set_weight_cutoff_coeff m),
    profile_pairing_fractional_cutoff_eq hUI hm _ 1 (step_succ_set_weight_cutoff_coeff m),
    coe_zero, coe_one, zero_mul, add_zero, one_mul]
  obtain ⟨pa, -⟩ := step_pairing_components hU hUI (Nat.le_succ m) ha' hA
  obtain ⟨pc, pt⟩ := step_pairing_components hU hUI le_rfl hc' hC
  simp only [pa, pc, pt, lt_self_iff_false, ↓reduceIte, coe_zero, zero_mul, add_zero]
  ring_nf
  rfl

end ShuktaAnalysis.Cone.ProfileStepRemoval
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation.ConstantProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space
open ShuktaAnalysis.Cone.ProfileStepRemoval

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

/-- Subtracts a constant weight from each profile level below the specified cutoff using truncated subtraction. -/
def subConstantDigitStep (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ ↦ a i μ - buildLocalModel n (fun _ : ℝ ↦ r) i μ

theorem constant_step_bounded_decreasing (n : ℕ) (r : ℝ≥0) : IsBoundedDecreasingDigitProfile n (buildLocalModel n (fun _ : ℝ ↦ r)) := bounded_decreasing_profile_of_step le_rfl measurable_const (fun _ ↦ le_rfl)

theorem sub_constant_step_bounded_decreasing (ha : IsBoundedDecreasingDigitProfile n a) (r : ℝ≥0) : IsBoundedDecreasingDigitProfile n (subConstantDigitStep n r a) := by
  convert bounded_decreasing_profile_tsub ha r using 1
  funext i μ
  by_cases hi : i < n
  · simp [subConstantDigitStep, buildLocalModel, hi]
  · simp [subConstantDigitStep, ha.2.2.2 i (by omega), buildLocalModel, hi]

/-- A constant below the terminal profile weight can be split off on the digit interval, leaving the truncated difference as the remainder. -/
theorem profile_eq_const_step_add_residual (ha : IsBoundedDecreasingDigitProfile n a) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ openDigitInterval p, a i μ = (buildLocalModel n (fun _ : ℝ ↦ r) + subConstantDigitStep n r a) i μ := by
  intro μ hin
  refine (add_tsub_cancel_of_le ?_).symm
  by_cases hi : i < n
  · simpa [buildLocalModel, hi] using (hra μ hin).trans (Order.digit_profile_slice_antitone ha μ (show i ≤ n - 1 by omega))
  · simp [buildLocalModel, hi]

open Finset NNReal in
/-- The valuation against consecutive steps splits into the combined profile valuation below the cutoff and one extra lower-profile digit pairing. -/
theorem profile_pairing_adjacent_steps_eq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {m} (hm : m < n) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) =
      limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) := open FractionalStepPairings DigitProfileExtraction DigitProfilePairing in by
  simp only [profile_pairing_fractional_cutoff_eq hUI hm _ 0 (step_set_weight_cutoff_coeff m),
    profile_pairing_fractional_cutoff_eq hUI hm _ 1 (step_succ_set_weight_cutoff_coeff m),
    coe_zero, coe_one, zero_mul, one_mul, add_zero]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ ↦ by
    rw [Pi.add_apply, restrict_digit_interval_add]
    exact digit_weight_pairing_add_left ⟨is_digit_weight_of_measurable_subset hU hUI, (is_supported_digit_weight_of_set hU hUI).2.2⟩
      (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i)

open Finset in
/-- Removing a constant from the upper profile splits the step valuation into a constant contribution and the residual profile and overlap pairings. -/
theorem profile_valuation_eq_after_const_split (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ)
    (hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) =
      m * digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) +
        (limitTowerPairing p n (subConstantDigitStep n r a + c) (buildLocalModel m (restrictedIdentityWeight U)) +
          ∑ i ∈ range n, digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
            (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) := open FractionalStepPairings DigitProfileExtraction DigitProfilePairing in by
  let w := restrictedIdentityWeight U
  let A := subConstantDigitStep n r a
  let R := buildLocalModel n (fun _ : ℝ ↦ r)
  have hd i : buildLocalModel (m + 1) w i - buildLocalModel m w i = if i = m then w else 0 := by
    unfold buildLocalModel
    split_ifs <;> first | omega | simp_all
  have hlast : digitWeightPairing p (restrictToDigitInterval p (A m ⊓ c m)) w =
      digitWeightPairing p (restrictToDigitInterval p (c m)) w := by
    unfold digitWeightPairing
    congr 1 with μ
    by_cases hin : μ ∈ U
    · simp [A, subConstantDigitStep, buildLocalModel, hm, restrictToDigitInterval, hUI hin,
        inf_eq_right.2 (le_tsub_of_add_le_right (hCardMulLoEq μ hin))]
    · simp [w, restrictedIdentityWeight, hin]
  simp only [profile_pairing_fractional_cutoff_eq hUI hm _ 0 (step_set_weight_cutoff_coeff m),
    NNReal.coe_zero, zero_mul, add_zero]
  dsimp [w] at hd
  simp_rw [hd, apply_ite, restrict_digit_interval_zero, digit_pairing_right_zero_eq]
  rw [sum_ite_eq', ite_eq_left (mem_range.2 hm), restrict_set_digit_weight_of_subset hUI, hlast]
  have cr (x : ℝ) : (m : ℝ) * x = ∑ _ ∈ range m, x := by simp
  rw [← add_assoc, cr, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have he : restrictToDigitInterval p ((a + c) i) = restrictToDigitInterval p (R i + (A + c) i) :=
    Set.indicator_congr fun μ hin ↦ by
      simpa [Pi.add_apply, add_assoc] using congrArg (· + c i μ) (profile_eq_const_step_add_residual ha hra i μ hin)
  rw [he, restrict_digit_interval_add, digit_weight_pairing_add_left ⟨is_digit_weight_of_measurable_subset hU hUI, (is_supported_digit_weight_of_set hU hUI).2.2⟩
    (digit_weight_restrict_profile (constant_step_bounded_decreasing n r) i)
    (digit_weight_restrict_profile ((sub_constant_step_bounded_decreasing ha r).add hc) i)]
  simp [buildLocalModel, (mem_range.mp hi).trans hm]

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

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

/-- The midpoint of the original and sheared box sums is assembled from the two clipped digit profiles. -/
theorem mid_shear_box_eq_clipped_profiles (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) =
      assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ := open Finset Set DigitAssemblyMidpoints in by
  obtain ⟨hA, hC⟩ : IsBoundedDecreasingDigitProfile (n + 1) (midpointLowerProfile a c) ∧
      IsBoundedDecreasingDigitProfile (n + 1) (midpointUpperProfile a c) := by
    obtain ⟨ha, ⟨A, hA⟩, da, za⟩ := ha
    obtain ⟨hc, ⟨C, hC⟩, dc, zc⟩ := hc
    have hd i μ := div_le_div_of_nonneg_right (add_le_add (da (i + 1) μ) (dc i μ)) (zero_le : (0 : ℝ≥0) ≤ 2)
    constructor
    · refine ⟨fun i ↦ ?_, ⟨A, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
      · cases i <;> dsimp [midpointLowerProfile] <;> fun_prop
      · cases i
        exacts [hA _ _, (min_le_left _ _).trans (hA _ _)]
      · cases i
        exacts [(min_le_left _ _).trans (da _ _), min_le_min (da _ _) (hd _ _)]
      · cases i <;> first | omega | ext μ; simp [midpointLowerProfile, za _ hi]
    · refine ⟨fun i ↦ (hc i).max (((ha (i + 1)).add (hc i)).div_const _), ⟨A + C, fun i μ ↦ ?_⟩,
        fun i μ ↦ max_le_max (dc i μ) (hd i μ), fun i hi ↦ ?_⟩
      · dsimp [midpointUpperProfile]
        bound [hA (i + 1) μ, hC i μ]
      · funext μ
        simp (disch := omega) [midpointUpperProfile, za, zc]
  have D {F : DigitSampleSpace → ZMod (p ^ (n + 1))} (hF : IsLocallyUniform (commonRefinement F E₂)) :=
    box_assembly_dist_sq_eq_profile_sum S ha hA (bounded_decreasing_profile_mono_depth hc (Nat.le_succ n)) hC hF
  have h := assemble_box_eq_of_unit_shear S hA hC 1
    (fun _ _ _ ↦ (min_le_right _ _).trans (le_max_right _ _)) β (κ : ZMod (p ^ (n + 1))) hE
  simp only [Fin.val_one, pow_one] at h
  refine mid_eq_of_equal_dist_sq_and_lower ?_ ?_ (PrimeDigitShears.prime_shear_dist_sq_ge_gap_energy S ha hc hE β κ)
  all_goals first | rw [D hE] | rw [← h, D (WeightedDigitAssembly.joint_uniform_add_left hE β _)]
  all_goals
    have z (f : ℝ → ℝ≥0) : digitWeightDistSq p f f = 0 := by simp [digitWeightDistSq]
    have hn : midpointUpperProfile a c n = 0 := by
      ext μ
      simp [midpointUpperProfile, ha.2.2.2 (n + 1) le_rfl, hc.2.2.2 n le_rfl]
    unfold submoduleDimensionGap
    rw [sum_range_succ', sum_range_succ, midpointLowerProfile, z, hc.2.2.2 n le_rfl, hn, z, add_zero, add_zero, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [show ∀ q : ℝ, q / 2 = q / 4 + q / 4 by intro; ring]
    apply congrArg₂ (· + ·) <;> unfold digitWeightDistSq digitWeightPairing <;> rw [← integral_div] <;>
      congr 1 <;> funext μ <;> by_cases h : μ ∈ openDigitInterval p
    all_goals
      simp (disch := assumption) only [restrictToDigitInterval, indicator_of_mem, indicator_of_notMem, Pi.sub_apply,
        midpointLowerProfile, midpointUpperProfile, sq_sub_min_average_eq_tsub_sq_div_four,
        sq_sub_max_average_eq_tsub_sq_div_four, NNReal.coe_zero]
      ring

end ShuktaAnalysis.Cone
end
end
end
