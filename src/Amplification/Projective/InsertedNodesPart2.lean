module

public import DigitFiltration.Fourier.ShiftEnergy
public import DigitFiltration.Fourier.ExactShiftedPairings
public import DigitFiltration.Assembly.FlatDigitBoxes
public import DigitFiltration.Assembly.TruncationAndStability
import DigitFiltration.Shears.CarrylessComparison
import DigitFiltration.Lifts.FiniteComparisonFrames
import DigitFiltration.Projective.SlicesAndFlats

/-! Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights. -/

@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

open Classical CompletedFamilyFiltration Function Finset in
/-- Lower-bounds the squared radial norm after inserting an additional projective node. -/
private theorem insert_node_norm_sq_lower_bound {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} N
    (z : OnePoint (ZMod p) → M.F) {v} (statusFlagWeight : v ∉ N) (u : M.F) r :
    radialNorm (realPlaceFourierKernel p N z r) ^ 2 + 2 * asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) u (primePointComplexFourierKernel N z) ≤
      radialNorm (realPlaceFourierKernel p (insert v N) (update z v u) r) ^ 2 := by
  have H := prime_point_complex_kernel_properties N z
  have H' := prime_point_complex_kernel_properties (insert v N) (update z v u)
  have hs := H'.two_objective_sub_norm_sq_le H.fin
  have hsum : ∑ w ∈ insert v N, asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p w) (update z v u w) (primePointComplexFourierKernel N z) =
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) u (primePointComplexFourierKernel N z) + ∑ w ∈ N, asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p w) (z w) (primePointComplexFourierKernel N z) := by
    have hFunctionalEquationData : ∑ w ∈ N, asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p w) (update z v u w) (primePointComplexFourierKernel N z) =
        ∑ w ∈ N, asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p w) (z w) (primePointComplexFourierKernel N z) :=
      sum_congr rfl fun w hw ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hw statusFlagWeight)]
    rw [sum_insert statusFlagWeight, update_self, hFunctionalEquationData]
  have he := H.eq
  unfold divisorDegree at hs he
  rw [sum_map] at hs he
  simp only [ProjectiveDigit.invFun_prime_field_point_apply] at hs he
  rw [hsum] at hs
  have h1 : radialNorm (realPlaceFourierKernel p N z r) = radialNorm (primePointComplexFourierKernel N z) := by rw [← prime_point_complex_kernel_eval N z r, norm_completed_filtration_eval]
  have h2 : radialNorm (realPlaceFourierKernel p (insert v N) (update z v u) r) =
      radialNorm (primePointComplexFourierKernel (insert v N) (update z v u)) := by
    rw [← prime_point_complex_kernel_eval _ _ r, norm_completed_filtration_eval]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (primePointComplexFourierKernel N z) (primePointComplexFourierKernel (insert v N) (update z v u)))]

private theorem projective_lift_congr_on_finset {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} N
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : primePointComplexFourierKernel N z = primePointComplexFourierKernel N z' := by
  have hd := (prime_point_complex_kernel_properties N z).dist_le_of_near_minimizers (prime_point_complex_kernel_properties N z')
  rw [Finset.sum_map] at hd
  simp only [ProjectiveDigit.invFun_prime_field_point_apply] at hd
  rw [Finset.sum_eq_zero fun v statusFlagWeight ↦ by rw [h v statusFlagWeight, dist_self]] at hd
  exact dist_le_zero.1 hd

open Function in
private theorem uniform_sheared_coords_of_uniform_family {p n : ℕ} [Fact p.Prime] {σ} [Fintype σ] [DecidableEq σ]
    {E : σ → DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform fun ω α ↦ E α ω) {i j} (hij : i ≠ j) c :
    IsLocallyUniform fun ω α ↦ shearResidueTuple E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y ↦ update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' ↦ by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Surjective g := fun y ↦ ⟨update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, update_of_ne hij.symm]
    · simp [g, update_of_ne h]⟩
  have h := hE.comp (equal_fiber_sizes_of_surjective_add_hom g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [shearResidueTuple, g]
  · simp [shearResidueTuple, g, update_of_ne h']

private theorem uniform_pair_of_uniform_family {p n : ℕ} [Fact p.Prime] {σ} [Fintype σ] [DecidableEq σ]
    {E : σ → DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform fun ω α ↦ E α ω) {i j} (hij : i ≠ j) :
    IsLocallyUniform (commonRefinement (E i) (E j)) :=
  hE.comp (equal_fiber_sizes_of_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) j)) fun q ↦
      ⟨Function.update (fun _ ↦ q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

open Function Finset in
private theorem shearedDigitFiltration_eq_update {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ} {σ} [Fintype σ] [DecidableEq σ] {i j}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hij : i ≠ j) {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (x : ZMod p) :
    extendFamilyToOnePoint (shearedDigitFiltration S n b E i j) (x : OnePoint (ZMod p)) =
      projectiveDigitPair S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        assembleDigitBox S n (fun α : {α // ¬(α = i ∨ α = j)} ↦ b α.1) (fun ω α ↦ E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := uniform_sheared_coords_of_uniform_family hE hij c
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (E := fun α ω ↦ shearResidueTuple E i j c α ω) hF
  set u : σ → W.M.F := fun α ↦ assemblePrimePowerDigitFiltration S n (b α) fun ω ↦ shearResidueTuple E i j c α ω with hNormParameterDef
  have hu : ∀ α, u α ∈ ℒ := fun α ↦ hmem α _ (prime_power_assembly_mem_cone S (hb α))
  let P : σ → Prop := fun α ↦ ¬(α = i ∨ α = j)
  have huniv : (univ : Finset σ) =
      insert i (insert j ((univ : Finset {α // P α}).map (Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (univ : Finset {α // P α}).map (Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((univ : Finset {α // P α}).map (Embedding.subtype P)) := by
    simp [P, hij]
  have node_prime_approx : extendFamilyToOnePoint (shearedDigitFiltration S n b E i j) (x : OnePoint (ZMod p)) = finsetBoxFold univ u := rfl
  have hui : u i = assemblePrimePowerDigitFiltration S n (b i) (projectiveLinearDigit (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω ↦ shearResidueTuple E i j c i ω) = projectiveLinearDigit (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [shearResidueTuple, projectiveLinearDigit, c]
    simp only [u, this]
  have hTermDomination : u j = assemblePrimePowerDigitFiltration S n (b j) (E j) := by
    simp only [u, shearResidueTuple, update_of_ne hij.symm]
  have hWitnessDecomposition : (fun a : {α // P α} ↦ u ((Embedding.subtype P) a)) = fun a : {α // P α} ↦ assemblePrimePowerDigitFiltration S n (b a.1) fun ω ↦ E a.1 ω := by
    funext a
    have ha := fun h ↦ a.2 (Or.inl h)
    simp only [Embedding.subtype_apply, u, shearResidueTuple, update_of_ne ha]
  rw [node_prime_approx, huniv, finset_box_fold_insert_of_mem_cone hCommonFlatSubcone hi (fun α _ ↦ hu α), finset_box_fold_insert_of_mem_cone hCommonFlatSubcone hj (fun α _ ↦ hu α),
    hCommonFlatSubcone.finset_box_map_embedding _ (fun α _ ↦ hu _), ← hCommonFlatSubcone.box_assoc_on_compatible_points (hu i) (hu j) (hCommonFlatSubcone.finset_box_fold_mem_cone fun α _ ↦ hu _), hWitnessDecomposition, hui, hTermDomination]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical Finset in
/-- Lower-bounds the squared norm of a sheared digit-filtration family after inserting a coupled node. -/
theorem shear_family_fourier_insert_pairing_ge (hW : HasExplicitDigitIntervalCriteria) (hij : i ≠ j) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis (E i) (E j) v L L')
    {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') (A : Finset σ) (hEventualTailBound : i ∉ A) (hSecondPivotNotMem : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (complementVar : DigitSampleSpace → Δ), Indep (E α) complementVar ∧ IsDeterminedBy (commonRefinement L Z') (commonRefinement (E α) complementVar) ∧
      IsDeterminedBy (commonRefinement (E α) complementVar) (commonRefinement L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) r) ^ 2 +
            2 * (t * totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ b i) fun _ ↦ b j) +
              ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ b i) - fun _ ↦ b j) m))
                (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, totalValuation p n (b α) -
              3 * t * excessGapTotalValuation p n N (fun _ ↦ b i) (fun _ ↦ b j) / (N.card - 2)) ≤
      radialNorm (realPlaceFourierKernel p (insert v N) (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) v
        (t • kernelPartitionFiltration W (commonRefinement L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α ↦ ¬(α = i ∨ α = j) with hP
  set remainingCoords : DigitSampleSpace → {α // P α} → ZMod (p ^ n) := fun ω α ↦ E α.1 ω with hRemainingCoordsDef
  set y₀ : W.M.F := assembleDigitBox S n (fun α : {α // P α} ↦ b α.1) remainingCoords with hRemainingFiltDef
  have hPairUniform := uniform_pair_of_uniform_family hE hij
  have hAuxiliaryInputUniform := (uniform_coordinate_partition hE fun α ↦ α = i ∨ α = j).snd
  have hind : Indep (commonRefinement (E i) (E j)) remainingCoords := by
    refine indep_of_disjoint_uniform_coordinates hE (fun α ↦ α = i ∨ α = j) (fun ω ω' h ↦ ?_) (fun ω ω' h ↦ ?_)
    · simp only [commonRefinement, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have hCandidateIsLUB : ∀ α : {α // P α}, IsBoundedDecreasingDigitProfile n (b α.1) := fun α ↦ hb α.1
  have hy₀ : IsNonpositiveOnFixedPoints y₀ ∧ IsFixedOverVariable remainingCoords y₀ := ⟨(digit_box_replication_family S hCandidateIsLUB).replication_bound remainingCoords hAuxiliaryInputUniform, digit_box_stabilizer_fixed S hCandidateIsLUB hAuxiliaryInputUniform⟩
  have hExcessErrorZero := (uniform_fourier_profiles_eq_transfers (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := pair_conv_pairing_ge_of_zero_err S (a := fun _ ↦ b i) (c := fun _ ↦ b j) hW (fun _ ↦ hb i) (fun _ ↦ hb j)
    (fun _ ↦ hint) hExcessErrorZero hk hPairUniform hind hy₀ statusFlagWeight hF t hZ'
  have hSupportHomIdentity : shiftedPairProfileConv S n N (fun _ ↦ b i) (fun _ ↦ b j) y₀ (E i) (E j) =
      primePointComplexFourierKernel N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) := by
    refine projective_lift_congr_on_finset N fun w hw ↦ ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw hInftyNotMemN
    | coe x => exact (shearedDigitFiltration_eq_update S hb hij hE x).symm
  have hPairingComparison := insert_node_norm_sq_lower_bound N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) statusFlagWeight (t • kernelPartitionFiltration W (commonRefinement L Z')) r
  have hip : ∑ α ∈ A, totalValuation p n (b α) ≤ conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ := by
    have hAuxiliaryPartitionLaw := Loc.commonRefinement hZ'.1 hZ'.2.1
    have hConcatenatedDefectFormula : IsFixedOverFiniteDigits (kernelPartitionFiltration W (commonRefinement L Z')) := (partitionFiltration_fixed_by_stabilizer hAuxiliaryPartitionLaw).fixed_over_finite_digits_of_local hAuxiliaryPartitionLaw
    have hOriginalDigitsAligned := fun α ↦ ((locally_uniform_pi_iff (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a ↦ conePairing (kernelPartitionFiltration W (commonRefinement L Z')) (assemblePrimePowerDigitFiltration S n (b a.1) fun ω ↦ E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a ↦ by
      simp only [hg]
      rw [cone_pairing_comm]
      exact assembled_pairing_nonneg S (hb a.1) (hOriginalDigitsAligned a.1) hConcatenatedDefectFormula
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = totalValuation p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, complementVar, hIndepComplement, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [partitionFiltration_eq_of_mutual_factor h1 h2]
      exact pairing_joint_partition_eq_valuation S (hb a.1) (hOriginalDigitsAligned a.1) hIndepComplement
    have hsub : ∑ α ∈ A, totalValuation p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [sum_congr rfl fun a ha ↦ hgA a (mem_subtype.1 ha),
        sum_subtype_eq_sum_filter (fun α ↦ totalValuation p n (b α)),
        filter_true_of_mem fun α hα ↦ ?_]
      rintro (h | h)
      · exact hEventualTailBound (h ▸ hα)
      · exact hSecondPivotNotMem (h ▸ hα)
    rw [hsub]
    refine (sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact pairing_finset_box_fold _ univ _
  rw [hSupportHomIdentity] at hC
  have hIndexPos : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip hIndexPos
  linarith

end ShuktaAnalysis
