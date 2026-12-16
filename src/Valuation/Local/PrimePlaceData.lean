module

public import Ultraproduct.WeightedGaussianLimits
public import Ultraproduct.BinaryPartitionLifts
import Filtration.Partition.GaussianPairLaws
public import Ultraproduct.FolnerReplication
public import ShuktaDegree.LatticeDegrees
public import RankedSubspace.IndependentSublattices
public import PolynomialFiltration.GeneratedPairings
public import Filtration.Partition.EntropyInputs
public import RankedSubspace.ClosedCorrespondence
import Ultraproduct.TightFiltrations
import Filtration.Partition.QuantileGeometry
import Valuation.Local.DominatedRealizations
public import RankedSubspace.FilteredSymmetries

/-! Constructs prime-local realizations with global saturation ranks and bounds finite prime sums of cutoff defects by transport entropy. -/

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
open Function
open Sum Matrix Finset RankedSubspaceSystem ValuedFiltration IndexedPartitionFiltration Real FiltrationMatrixInput Set ShiftedLatticeFiltration SubspaceSystem.Sub Fintype LocalRankComparison
universe u

namespace LocalRankComparison
section
open ContinuousValuedLattice RichIndex
section
variable {N : Type} [AlphabetFamily N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N} {x x' : IndexedPartitionFiltration N}

theorem pair_input_valid (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (commonRefinement x x' ϑ).IsAdmissibleInput Q :=
  ⟨fun b ↦ by cases b; exacts [hx, hx'], fun _ ↦ ⟨true, fun _ ↦ rfl⟩⟩
theorem pair_val_flip_shift (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (commonRefinement x x' ϑ) = ϑ + f (commonRefinement x' x (-ϑ)) := by
  have := h.pairInput_eq_pair_shift_add hx hx' 0 ϑ
  rw [h.pair_input_comm hx hx', h.pairInput_eq_pair_shift_add hx' hx, sub_zero, add_zero, zero_sub] at this
  linarith
variable (f x x') in
def scaledMidpointDistance (ϑ : ℝ) : ℝ := f (commonRefinement x x' ϑ) - ϑ + (f (commonRefinement x' x ϑ) - ϑ)

private theorem pair_input_map_eq (φ : IndexedPartitionFiltration N → IndexedPartitionFiltration N) (ϑ : ℝ) :
    (commonRefinement x x' ϑ).mapFiltrations φ = commonRefinement (φ x) (φ x') ϑ := by
  simp only [mapFiltrations, commonRefinement, apply_ite]

theorem symPairExcess_move_invariant (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (ConfigSpace N)}
    (hg : IsFiniteRenaming g) : scaledMidpointDistance f (x.move g) (x'.move g) = scaledMidpointDistance f x x' := by
  funext ϑ
  simp only [scaledMidpointDistance, ← h.move _ g (pair_input_valid hx hx' ϑ) hg, ← h.move _ g (pair_input_valid hx' hx ϑ) hg,
    pair_input_map_eq]
theorem symPairExcess_add_disjoint_eq (h : UniformDegreeEstimates HasFiniteFiltrationSupport f) {I I' : Finset N} (hI : x.IsSupportedFiltration I)
    (hI' : x'.IsSupportedFiltration I) {w : IndexedPartitionFiltration N} (hw' : w.IsSupportedFiltration I') (hd : Disjoint I I') :
    scaledMidpointDistance f (x.add w) (x'.add w) = scaledMidpointDistance f x x' := by
  funext ϑ
  simp only [scaledMidpointDistance, ← h.context _ I I' w (pair_input_valid ⟨_, hI⟩ ⟨_, hI'⟩ ϑ)
      (fun b ↦ by cases b; exacts [hI, hI']) ⟨_, hw'⟩ hw' hd,
    ← h.context _ I I' w (pair_input_valid ⟨_, hI'⟩ ⟨_, hI⟩ ϑ) (fun b ↦ by cases b; exacts [hI', hI]) ⟨_, hw'⟩ hw' hd,
    pair_input_map_eq]
variable [DecidableEq N]

theorem shift_loss_eq_integral_excess (R : LocalSubspaceRealization Q f) (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    local_scalar_map_eq_valuation_shift n n' ϑ = f (commonRefinement x x' ϑ) - ϑ := by
  have p : R.T.approx_tensor_pow (-ϑ) (R.U x') = (ShiftedValuedLattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.shift_eq_lattice_shift_neg, neg_neg]
    rfl
  rw [← R.toReal_rel_shift_eq hx hx' h, ← hn, p, ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel,
    ENNReal.toReal_ofReal (rel_nonneg _ _)]
  rfl
end

section
variable {q : ℕ} {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex}

variable (x) in
def modularBasisCoordinates (A : Finset (Fin q)) (s : Fin q → Bool) : IndexedPartitionFiltration RichIndex :=
  IndexedPartitionFiltration.joinVal A fun i ↦ (x (s i)).embedCopyFiltration i

private theorem disjoint_copy_image_fin {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (pairCopyEmbed i)) (I.image (pairCopyEmbed j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (pairCopyEmbed_injective e).1.symm)
theorem disjoint_copy_image_cube_supp {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (pairCopyEmbed i)) (A.biUnion fun j ↦ I.image (pairCopyEmbed j)) :=
  (disjoint_biUnion_right _ _ _).2 fun j hj ↦ disjoint_copy_image_fin (j := j) fun e ↦ h (e ▸ hj)
theorem cubeInput_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    modularBasisCoordinates x (insert i A) s = ((x (s i)).embedCopyFiltration i).add (modularBasisCoordinates x A s) :=
  joinVal_insert_eq_add A i _
theorem cubeInput_update_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    modularBasisCoordinates x A (update s i b) = modularBasisCoordinates x A s := by
  unfold modularBasisCoordinates IndexedPartitionFiltration.joinVal
  funext t
  have e (j) (hj : j ∈ A) : (x (update s i b j)).embedCopyFiltration j t = (x (s j)).embedCopyFiltration j t := by
    rw [update_of_ne (ne_of_mem_of_not_mem hj h)]
  split_ifs
  exacts [sup_congr rfl e, inf_congr rfl e]
variable (hx : ∀ b, (x b).IsSupportedFiltration I)
include hx

theorem cubeInput_supp (A : Finset (Fin q)) (s : Fin q → Bool) : (modularBasisCoordinates x A s).IsSupportedFiltration (A.biUnion fun j ↦ I.image (pairCopyEmbed j)) :=
  isSupported_joinVal_disjoint A _ _ (fun i _ ↦ (hx _).embedCopyFiltration i) fun _ _ _ _ ↦ disjoint_copy_image_fin
variable {f : FiltrationFunctional RichIndex} (h : UniformDegreeEstimates HasFiniteFiltrationSupport f)
include h

theorem symPairExcess_copy_flip (c : ℕ) (b : Bool) :
    scaledMidpointDistance f ((x b).embedCopyFiltration c) ((x !b).embedCopyFiltration c) = scaledMidpointDistance f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
  rw [hg _ (hx b), hg _ (hx !b), symPairExcess_move_invariant h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [funext fun _ ↦ add_comm _ _, rfl]
theorem symPairExcess_cube_edge_eq (s : Fin q → Bool) (i : Fin q) :
    scaledMidpointDistance f (modularBasisCoordinates x .univ s) (modularBasisCoordinates x .univ (update s i !s i)) =
      scaledMidpointDistance f (x true) (x false) := by
  have hi := notMem_erase i univ
  rw [← insert_erase (mem_univ i), cubeInput_insert, cubeInput_insert, update_self,
    cubeInput_update_not_mem hi, symPairExcess_add_disjoint_eq h ((hx _).embedCopyFiltration i)
      ((hx _).embedCopyFiltration i) (cubeInput_supp hx _ s) (disjoint_copy_image_cube_supp hi)]
  exact symPairExcess_copy_flip hx h i (s i)
end

variable (Z : ShuktaConstructionData) {x x' : IndexedPartitionFiltration RichIndex}

theorem global_pair_val_eq_shift_add_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) :
    Z.J (commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : jointSlopeMeasure (Z.F x) (Z.F x') = bivariateGaussianLaw p q r :=
    measure_eq_of_real_Ici_prod_Ici fun a b ↦ by rw [joint_slope_real_Ici_prod_Ici, bivariateGaussianLaw_quadrant_eq, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [dist_sq_eq_slope_difference_moment, law, integral_sub_sq_bivariateGaussian]
  rw [Z.rep.pair_val_eq_shift_add_excess_integral isAdmissibleClass_finiteSupport Z.model hx hx' ϑ, law, integral_excess_bivariateGaussian hd]
theorem symPairExcess_global_eq_two_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    scaledMidpointDistance Z.J x x' = fun ϑ ↦ 2 * gaussianExcessIntegral (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [scaledMidpointDistance, global_pair_val_eq_shift_add_excess Z hx hx', global_pair_val_eq_shift_add_excess Z hx' hx, dist_comm]
  ring
theorem global_dist_sq_eq_two_integral_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) : IntegrableOn (scaledMidpointDistance Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, scaledMidpointDistance Z.J x x' ϑ :=
  Z.rep.dist_sq_eq_norm_sq_sub_pairing isAdmissibleClass_finiteSupport Z.model hx hx'
theorem cubeInput_antipodal_dist_sq {q : ℕ} {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex} (hx : ∀ b, (x b).IsSupportedFiltration I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (modularBasisCoordinates x A s)) (Z.F (modularBasisCoordinates x A fun i ↦ !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [modularBasisCoordinates, joinVal_empty_eq_zero]
  | insert i A hi ih =>
    have h1 := (hx (s i)).embedCopyFiltration i
    have h2 := (hx !s i).embedCopyFiltration i
    have h3 := cubeInput_supp hx A s
    have h4 := cubeInput_supp hx A fun i ↦ !s i
    have hd := disjoint_copy_image_cube_supp (I := I) hi
    simp only [cubeInput_insert]
    rw [Z.add _ _ _ _ h1 h3 hd, Z.add _ _ _ _ h2 h4 hd, Indep.dist_sq_convolve_eq_add_of_indep (Z.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _) (SubspaceSystem.isClosedFamily_generatedSubspaces _) Z.rep.mass
      (fun a ↦ .gen ⟨_, a, ⟨_, h1⟩, h1, rfl⟩) (fun a ↦ .gen ⟨_, a, ⟨_, h3⟩, h3, rfl⟩)
      (fun a ↦ .gen ⟨_, a, ⟨_, h2⟩, h2, rfl⟩) (fun a ↦ .gen ⟨_, a, ⟨_, h4⟩, h4, rfl⟩)
      ((Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model ⟨_, h1⟩).1.trans
        (Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model ⟨_, h2⟩).1.symm), ih,
      (global_dist_sq_eq_two_integral_excess Z ⟨_, h1⟩ ⟨_, h2⟩).2,
      symPairExcess_copy_flip hx Z.model.degree_bounds_at_two_thousand i (s i), ← (global_dist_sq_eq_two_integral_excess Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      card_insert_of_notMem hi]
    push_cast
    ring
variable {ℓ : ℕ} (hℓ : ℓ.Prime)
include hℓ

theorem log_prime_mul_val_sub_prime_le {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput RichIndex ρ κ}
    (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) {C : ℝ} (hC : ∀ sh w, IsTransportWeight s.v sh w → weightedLogEntropy s.v w ≤ C) :
    log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectBounds.star s hs {ℓ} (by simpa) ε hε
  simp at le
  linarith [hC sh w hw]
theorem symPairExcess_global_sub_two_le_prime (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) :
    scaledMidpointDistance Z.J x x' ϑ - 2 ≤ scaledMidpointDistance (Z.Δ ℓ) x x' ϑ := by
  have c (y y') (hy : HasFiniteFiltrationSupport y) (hy' : HasFiniteFiltrationSupport y') :=
    log_prime_mul_val_sub_prime_le Z hℓ (pair_input_valid hy hy' ϑ) (C := log 2) fun sh w hw ↦ by
      have row := hw.row ()
      simp only [sum_bool] at row
      have partitionEntropy := binEntropy_le_log_two (p := w () true)
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at partitionEntropy
      simpa [weightedLogEntropy, commonRefinement, sum_bool, Finset.univ_unique] using partitionEntropy
  have two : log 2 ≤ log ℓ := log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [scaledMidpointDistance]
  nlinarith [log_pos one_lt_two]
variable (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ))
include R

/-- Embeds finitely supported inputs into the prime place with squared distances given by symmetric excess integrals. -/
theorem exists_prime_place_embedding : ∃ n : Subtype HasFiniteFiltrationSupport → R.T.X, ∀ x x',
    IntegrableOn (scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt hp using fun y : Subtype _ ↦
    R.exists_filtered_elem isAdmissibleClass_finiteSupport Z.model (Z.model.isDominatedLocalValuation_prime hℓ) y.2
  refine ⟨pt, fun y y' ↦ ?_⟩
  have h := Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ
  unfold scaledMidpointDistance
  simp only [← shift_loss_eq_integral_excess R h y.2 y'.2 (hp y).1 (hp y').1, ← shift_loss_eq_integral_excess R h y'.2 y.2 (hp y').1 (hp y).1]
  exact ⟨(ShiftedLatticeFiltration.integrableOn_shift_loss_pos _ _).add (ShiftedLatticeFiltration.integrableOn_shift_loss_pos _ _),
    fun _ _ hr ↦ add_le_add (rel_le_rel_of_right_ge _ (monotone_filtration_shift_orbit _ hr))
      (rel_le_rel_of_right_ge _ (monotone_filtration_shift_orbit _ hr)),
    fun _ ↦ add_nonneg (rel_nonneg _ _) (rel_nonneg _ _),
    by rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, sq_sqrt]; exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
      fun r _ ↦ add_nonneg (rel_nonneg _ _) (rel_nonneg _ _))⟩
/-- Hypercube CAT(0) comparison shows the prime excess integral dominates the global excess integral. -/
theorem integral_global_excess_le_prime {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex} (hx : ∀ b, (x b).IsSupportedFiltration I) :
    ∫ ϑ in Ioi 0, scaledMidpointDistance Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, scaledMidpointDistance (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨placeEmbed, hPlaceEmbedSpec⟩ := exists_prime_place_embedding Z hℓ R
  have plus (b) : (x b).HasFiniteFiltrationSupport := ⟨I, hx b⟩
  have cont : Continuous (scaledMidpointDistance Z.J (x true) (x false)) :=
    symPairExcess_global_eq_two_excess Z (plus true) (plus false) ▸ continuous_const.mul (continuous_gaussian_excess _)
  refine integral_Ioi_le_of_scaled_bound (global_dist_sq_eq_two_integral_excess Z (plus true) (plus false)).1 fun n hn ξ hξ ↦ ?_
  have hDimPosReal : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc (s : Fin (n ^ 2) → Bool) : (modularBasisCoordinates x .univ s).HasFiniteFiltrationSupport :=
    ⟨_, cubeInput_supp hx _ s⟩
  have diag (s : Fin (n ^ 2) → Bool) :
      2 * ((n : ℝ) ^ 2 * (∫ t in 0..ξ, scaledMidpointDistance Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (placeEmbed ⟨_, pc s⟩) (placeEmbed ⟨_, pc fun i ↦ !s i⟩) ^ 2 := by
    obtain ⟨int, -, nn, hsq⟩ := hPlaceEmbedSpec ⟨_, pc s⟩ ⟨_, pc fun i ↦ !s i⟩
    have hCubeAntipodalDist : dist (Z.F (modularBasisCoordinates x .univ s)) (Z.F (modularBasisCoordinates x .univ fun i ↦ !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg hDimPosReal.le dist_nonneg)).1 (by
        rw [cubeInput_antipodal_dist_sq Z hx, card_univ, Fintype.card_fin]; push_cast; ring)
    have low := scaled_intervalIntegral_sub_le_Ioi cont int nn hDimPosReal hξ fun t ↦ by
      have g := symPairExcess_global_sub_two_le_prime Z hℓ (pc s) (pc fun i ↦ !s i) (n * t)
      simp only [symPairExcess_global_eq_two_excess Z (pc _) (pc _), hCubeAntipodalDist, gaussian_excess_scale_homog hDimPosReal.le] at g
      simp only [symPairExcess_global_eq_two_excess Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (sum_le_sum fun s _ ↦ diag s).trans
    ((sum_cube_antipodal_dist_sq_le_edges _ fun s ↦ placeEmbed ⟨_, pc s⟩).trans_eq
      (sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ by
        rw [(hPlaceEmbedSpec ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, symPairExcess_cube_edge_eq hx (Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ)]))
  simp at key
  nlinarith
/-- On nonnegative shifts, every prime valuation Δ ℓ agrees with the global valuation J on pairs. -/
theorem prime_delta_pair_eq_global_of_nonneg (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) {ϑ : ℝ} (hStepNonneg : 0 ≤ ϑ) :
    Z.Δ ℓ (commonRefinement x x' ϑ) = Z.J (commonRefinement x x' ϑ) := by
  obtain ⟨I, hI⟩ := tight_of_eventual_support_bound (fun b : Bool ↦ if b then x else x')
    fun b ↦ by cases b; exacts [hx', hx]
  have P := (exists_prime_place_embedding Z hℓ R).choose_spec ⟨x, hx⟩ ⟨x', hx'⟩
  have le (t : ℝ) := And.intro (Z.model.primeDefectBounds.le ℓ hℓ _ (pair_input_valid hx hx' t))
    (Z.model.primeDefectBounds.le ℓ hℓ _ (pair_input_valid hx' hx t))
  have e := eq_of_le_and_integral_ge_Ioi P.1 (global_dist_sq_eq_two_integral_excess Z hx hx').1
    (fun t ↦ add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_global_excess_le_prime Z hℓ R hI) P.2.1 (symPairExcess_global_eq_two_excess Z hx hx' ▸ continuous_const.mul (continuous_gaussian_excess _)) hStepNonneg
  simp only [scaledMidpointDistance] at e
  linarith [(le ϑ).1, (le ϑ).2]
end
variable (Z : ShuktaConstructionData) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ)) (hp : HasGaussianPairFormula HasFiniteFiltrationSupport (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → IndexedPartitionFiltration RichIndex} (hx : ∀ i, (x i).HasFiniteFiltrationSupport) (b : κ → ℝ)
include hℓ hp hx

theorem int_comb_limitStep_mem_C_and_le :
    matrixSupSubspace v (fun i ↦ R.upperRayWithBot (x i) (b i)) ∈ R.T.C ρ ∧
      matrixSupSubspace v (fun i ↦ R.upperRayWithBot (x i) (b i)) ≤ R.T.o.pow ρ :=
  have hr := fun i ↦ (R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).1 hp (hx i) (b i)).1
  ⟨ClosedSubspaceSystem.matrixSup_mem_closed v fun i ↦ (hr i).1, matrix_sup_le_pow_of_forall_le v fun i ↦ (hr i).2.1.trans_eq (subspace_pow_unit_eq _)⟩

/-- The local saturation rank of an integer matrix combination equals the global rational subspace rank. -/
theorem localLevelRank_zero_eq_global :
    R.T.endomorphismRank (R.T.saturateSubspace (matrixSupSubspace v fun i ↦ R.upperRayWithBot (x i) (b i))) =
      subspaceRank (matrixSpanSubspace v fun i ↦ (Z.F (x i)).step (b i)) := by
  classical
  have U := (Z.model.isDominatedLocalValuation_prime hℓ).1
  have H := fun i ↦ R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport U hp (hx i)
  have A := fun i ↦ R.limitStep_antitone isAdmissibleClass_finiteSupport U hp (hx i)
  have m := fun t ↦ int_comb_limitStep_mem_C_and_le Z hℓ R hp v hx fun i ↦ t + b i
  let F t := R.T.endomorphismRank (R.T.saturateSubspace (matrixSupSubspace v fun i ↦ R.upperRayWithBot (x i) (t + b i)))
  let G t := subspaceRank (matrixSupSubspace (castIntMatrix ℚ v) fun i ↦ (Z.F (x i)).step (t + b i))
  have hf : Antitone F := fun t t' h ↦ sat_rank_mono_of_le (m t').1 (m t).1 (m t).2 (monomial_span_mono v fun i ↦ A i (by linarith))
  have hg : Antitone G := fun t t' h ↦ subspace_rank_mono (monomial_span_mono _ fun i ↦ (Z.F (x i)).anti (by linarith))
  let c δ : FiltrationMatrixInput RichIndex ρ (κ ⊕ ρ) := ⟨fromCols v 1, Sum.elim x fun _ ↦ inducedConstruction, Sum.elim (-b) fun _ ↦ δ⟩
  have cv δ : (c δ).IsAdmissibleInput HasFiniteFiltrationSupport :=
    ⟨rec hx fun _ ↦ isAdmissibleClass_finiteSupport.zero, fun j ↦ ⟨.inr j, fun j' ↦ by simp [c, one_apply]⟩⟩
  have S1 δ t : R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace (c δ) t)) = if t ≤ δ then (card ρ : ℝ) else F t := by
    simp only [LocalSubspaceRealization.levelSubspace, c]
    rw [int_comb_fromCols_one_eq_sup_pow (V := R.upperRayWithBot inducedConstruction (t - δ)) v fun _ ↦ rfl,
      R.limitStep_zero_eq_ite isAdmissibleClass_finiteSupport U hp]
    by_cases h : t ≤ δ <;> simp [h, F, sup_eq_right.2 (m t).2, sat_rank_o_pow_eq_card]
  have S2 δ t : matrixFiltrationIntegrand (c δ).v (fun i ↦ Z.F ((c δ).x i)) (c δ).β t =
      (if t ≤ δ then (card ρ : ℝ) else G t) - if t < 0 then (card ρ : ℝ) else 0 := by
    simp only [matrixFiltrationIntegrand, matrixSpanSubspace_eq_matrixSup, c, castIntMatrix, fromCols_map,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
    rw [int_comb_fromCols_one_eq_sup_pow (V := (Z.F inducedConstruction).step (t - δ)) _ fun _ ↦ rfl, Z.rep.zero,
      zero_filtration_step]
    by_cases h : t ≤ δ <;> simp [h, G, rank_top_eq_card_mul_system_rank, Z.rep.mass]
  have hI := @intervalIntegral_eq_of_trunc_integrals F G (fun r ↦ if r < 0 then (card ρ : ℝ) else 0) (card ρ) hf hg
    (fun δ ↦ ?_) (fun δ ↦ ?_) (fun δ ↦ ?_)
  have hu := tendsto_finsetSum univ fun i _ ↦ tendsto_sub_nhds_zero_iff.2 (tendsto_gaussian_tail_left (x i).norm (b i))
  rw [sum_const_zero] at hu
  simpa [F, G, matrixSpanSubspace_eq_matrixSup] using (le_at_zero_of_intervalIntegral_eq hf hg hI hu fun ε hε ↦ (ranked_int_comb_diff_le_sum (castIntMatrix ℚ v)
      fun i ↦ (Z.F (x i)).anti (by linarith)).trans_eq (sum_congr rfl fun i _ ↦ by
        simp [Z.rep.realization_step_rank_eq_gaussian isAdmissibleClass_finiteSupport Z.model, hx, neg_add_eq_sub])).antisymm
    (le_at_zero_of_intervalIntegral_eq hg hf (fun h ↦ (hI h).symm) hu fun ε hε ↦
      (sat_rank_int_comb_diff_le_sum v (fun i ↦ (H i _).1) (fun i ↦ (H i _).1) fun i ↦ A i (by linarith)).trans_eq
        (sum_congr rfl fun i _ ↦ by simp [H, neg_add_eq_sub]))
  any_goals simp only [← S1, ← S2]
  · exact (R.scaled_val_sandwich_integrals isAdmissibleClass_finiteSupport U hp _ (cv δ)).1
  · exact matrixFiltrationIntegrand_integrable Z.rep.mass (cv δ).2 _ _
  · have hs := cv δ
    generalize c δ = s at hs ⊢
    refine Eq.trans ?_ ((Z.rep.deg s hs).symm.trans (integralDegreeFunctional_eq_degree Z.F s))
    have hB := R.scaled_val_sandwich_integrals isAdmissibleClass_finiteSupport U hp s hs
    have hc ξ (hξ : 0 < ξ) : (s.scaleFiltration ξ).IsAdmissibleInput HasFiniteFiltrationSupport :=
      ⟨fun i ↦ isAdmissibleClass_finiteSupport.scale (hs.1 i) hξ, hs.2⟩
    have hm := fun r ↦ int_comb_limitStep_mem_C_and_le Z hℓ R hp s.v hs.1 fun i ↦ r - s.β i
    apply le_antisymm
    · refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
        (fun n : ℕ ↦ (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
        (.of_forall fun r n m hnm ↦ sub_le_sub_right (monotoneOn_local_shift_div (hm r).1 (hm r).2
          n.cast_add_one_pos m.cast_add_one_pos (by simpa)) _)
        (.of_forall fun r ↦ ((ClosedSubspaceSystem.saturateSubspace_spec (hm r).1 (hm r).2).2.2.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n ↦
        le_of_mul_sub_const_le_mul fun ξ hξ ↦ (hB.2 _ ξ (by positivity) hξ).2.1.trans
          ((Z.model.primeDefectBounds.le ℓ hℓ _ (hc ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
    · obtain ⟨C, hC⟩ := exists_upper_bound_weightedLogEntropy s.v
      refine le_of_mul_sub_const_le_mul (C := C / log ℓ) fun ξ hξ ↦ ?_
      have h := log_prime_mul_val_sub_prime_le Z hℓ (hc ξ hξ) hC
      rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (log_pos (mod_cast hℓ.one_lt))] at h
      linarith [(hB.2 1 ξ one_pos hξ).2.2]
end LocalRankComparison
namespace ShuktaConstructionData
variable (Z : ShuktaConstructionData)

theorem pair_val_eq_shift_add_excess_integral {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ)) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport)
    (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) : Z.Δ ℓ (commonRefinement x x' ϑ) = Z.J (commonRefinement x x' ϑ) :=
  (le_total 0 ϑ).elim (prime_delta_pair_eq_global_of_nonneg Z hℓ R hx hx') fun h ↦ by
    rw [pair_val_flip_shift (Z.model.isDominatedLocalValuation_prime hℓ).1 hx hx',
      pair_val_flip_shift Z.model.degree_bounds_at_two_thousand hx hx',
      prime_delta_pair_eq_global_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem prime_delta_has_gaussian_pair_formula {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ)) : HasGaussianPairFormula HasFiniteFiltrationSupport (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc ↦ (Z.pair_val_eq_shift_add_excess_integral hℓ R hx hx' ϑ).trans (by
    rw [global_pair_val_eq_shift_add_excess Z hx hx', Z.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport Z.model hx hx' hc])

/-- Prime-local integral realization, equivariant action, and localization morphism for a prime ℓ. -/
structure PrimeLocalData (ℓ : ℕ) where
  R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)
  act : R.T.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  act_unit_equivariant : ∀ (g : finiteRenamingGroup RichIndex) x, x.HasFiniteFiltrationSupport → act.app g (R.U x) = R.U (x.move g.1)
  localizationMorphism : SaturatedSubspaceEmbedding Z.M R.T
  loc_step_eq_limit : ∀ x b, x.HasFiniteFiltrationSupport → localizationMorphism.localSubspaceOrderHom ((Z.F x).step b) = R.upperRayWithBot x b

/-- Constructs prime-local integral realization data for every prime ℓ. -/
theorem exists_prime_local_data {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.PrimeLocalData ℓ) := by
  have hu := Z.model.isDominatedLocalValuation_prime hℓ
  obtain ⟨R⟩ := nonempty_lattice_rep isAdmissibleClass_finiteSupport Z.model hu
  have hp := Z.prime_delta_has_gaussian_pair_formula hℓ R
  obtain ⟨b, hb⟩ := exists_saturated_subspace_embedding Z.M Z.rep.mass R.T (indexedStepFamily HasFiniteFiltrationSupport Z.F)
    (fun p ↦ R.upperRayWithBot p.1.1 p.2) (by convert Z.gen; ext; simp [indexedStepFamily, stepSubspaceImage, eq_comm])
    (fun p ↦ (R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand hp p.1.2 p.2).1)
    ⟨(⟨inducedConstruction, isAdmissibleClass_finiteSupport.zero⟩, 0), by simp [indexedStepFamily, Z.rep.zero, zero_filtration_step],
      by simp [R.limitStep_zero_eq_ite isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand hp]⟩
    fun v a ↦ localLevelRank_zero_eq_global Z hℓ R hp v (fun i ↦ (a i).1.2) _
  exact ⟨⟨R, _, (R.exists_equivariant_group_action isAdmissibleClass_finiteSupport hu.1).choose_spec, b, fun x c hx ↦ hb (⟨x, hx⟩, c)⟩⟩

namespace PrimeLocalData
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)
include hℓ
theorem has_prime_shift_action : D.R.T.IsPadicScalingAt ℓ := D.R.has_prime_shift_action hℓ isAdmissibleClass_finiteSupport Z.model
theorem exists_equivariant_local_action (g : finiteRenamingGroup RichIndex) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.localizationMorphism.localSubspaceOrderHom S) = D.localizationMorphism.localSubspaceOrderHom ((Z.toFilteredSubspaceSystem2.act.hom g).app ι S) := by
  refine D.localizationMorphism.exists_equivariant_local_action Z.rep.mass _ Z.toFilteredSubspaceSystem2.subspace_action_preserves_rank _ Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  erw [D.loc_step_eq_limit x c hx, Z.toFilteredSubspaceSystem2.realization_step_equivariant g x c hx]
  exact (D.R.act_limitStep_equivariant isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).1 (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) _ D.act_unit_equivariant g hx c).trans
    (D.loc_step_eq_limit _ c (isAdmissibleClass_finiteSupport.move hx g.2)).symm
end PrimeLocalData
end ShuktaConstructionData
namespace AdelicEntropyBound
section
open SubspaceSystem
section PP
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem monomial_span_le_of_forall_map_le {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).localFiltrationBoxDefect (fun j ↦ v j i) ≤ B) : matrixSupSubspace v U ≤ B :=
  Finset.sup_le fun i _ ↦ h i
theorem matrixSup_fromCols_elim (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixSupSubspace (fromCols v v') U = matrixSupSubspace v (fun i ↦ U (.inl i)) ⊔ matrixSupSubspace v' fun i ↦ U (.inr i) := by
  simp only [matrixSupSubspace, ← univ_disjSum_univ, sup_disjSum, fromCols_apply_inl, fromCols_apply_inr]
theorem mem_int_comb_one_iff [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (matrixSupSubspace (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit ↦ x j) ∈ (U j).1 := by
  rw [subspace_restrict_le]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert mem_indexed_subspace_product.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [sum_prod_type, one_apply]
  · intro h
    refine ⟨fun p ↦ x p.2, mem_indexed_subspace_product.2 h, funext fun j ↦ ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [sum_prod_type, one_apply]
theorem int_comb_one_inf_pow_eq [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    matrixSupSubspace (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = matrixSupSubspace 1 fun j ↦ V ⊓ U j := by
  ext x
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_int_comb_one_iff, mem_subspace_coordinate_power, forall_and, and_comm]
omit [Fintype ρ] in
theorem full_col_rank_of_unit_cols [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStdBasisCols v) : IsSplitSurjective v := by
  classical
  choose f hf using h
  refine ⟨of fun i j ↦ if i = f j then 1 else 0, fun j j' ↦ ?_⟩
  simp [mul_apply, hf] <;> split_ifs
end PP

section Rel
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_sup_le_add_rel (A A' B : M.toSubspaceSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  (M.rel_triangle_bound _ (B ⊔ A') _).trans (add_le_add (M.rel_sup_sup_le A B A') (by simpa [sup_comm] using M.rel_sup_sup_le A' B B))
theorem rel_int_comb_le_sum_rel (v : Matrix ρ κ R) (U : κ → M.toSubspaceSystem.Sub Unit) (B : M.toSubspaceSystem.Sub ρ) :
    M.rel (matrixSupSubspace v U) B ≤ ∑ i, M.rel ((U i).localFiltrationBoxDefect fun j ↦ v j i) B := by
  unfold matrixSupSubspace
  induction (univ : Finset κ) using cons_induction with
  | empty => simp [M.rel_eq_zero_of_le]
  | cons a s ha ih =>
    rw [sup_cons, sum_cons]
    exact (rel_sup_le_add_rel M _ _ B).trans (add_le_add le_rfl ih)
theorem sum_rel_monotone_chain_eq_telescope {A : ℕ → M.toSubspaceSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => simp [M.rel_eq_zero_of_le]
  | succ n ih => rw [sum_range_succ, ih, M.rel_add (h n.zero_le) (h n.le_succ), add_comm]
end Rel

section RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem box_subspace_eq_int_comb_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    PolynomialFiltrations.coordinateProduct U = matrixSupSubspace (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx ↦ mem_int_comb_one_iff.2 fun j ↦ ?_) (le_iInf fun j x hx ↦ ?_)
  · convert mem_subspace_pullback.1 ((iInf_le _ j : PolynomialFiltrations.coordinateProduct U ≤ _) hx) using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine mem_subspace_pullback.2 ?_
    convert (mem_int_comb_one_iff.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem rank_sup_diff_le_of_le {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    subspaceRank (B ⊔ C) - subspaceRank B ≤ subspaceRank (A ⊔ C) - subspaceRank A := by
  linarith [subspace_rank_modular B C, subspace_rank_modular A C, strictMono_subspace_rank.monotone (inf_le_inf_right C h)]
theorem rank_sup_col_defect_diff_le (t : Matrix ρ Unit K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.map t ≤ B) :
    subspaceRank (B ⊔ U'.map t) - subspaceRank B ≤ subspaceRank U' - subspaceRank U := by
  linarith [sup_eq_right.2 (subspace_map_mono t h) ▸ rank_sup_diff_le_of_le hB (U'.map t), rank_eq_matrix_image_add_kernel t U, rank_eq_matrix_image_add_kernel t U', strictMono_subspace_rank.monotone (inf_le_inf_right ((⊥ : M.Sub ρ).pullbackTensorValuation t) h)]
theorem rank_int_comb_one_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    subspaceRank (matrixSupSubspace (1 : Matrix ρ ρ K) U) = ∑ j, subspaceRank (U j) := by
  have e := subspace_restrict_le (1 : Matrix ρ ρ K) U
  have hp : (matrixSupSubspace (1 : Matrix ρ ρ K) U).map
      (.of fun (p : Unit × ρ) j ↦ (1 : Matrix ρ ρ K) p.2 j) = indexedSubspaceProduct U := by
    rw [e]
    refine (subspace_map_map_eq_mul _ _ _).trans ?_
    convert subspace_map_one (indexedSubspaceProduct U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [one_apply]
  rw [← subspace_rank_product_eq_sum U]
  exact le_antisymm (e ▸ subspace_rank_matrix_map_le _ _) (hp ▸ subspace_rank_matrix_map_le _ _)
end RankedSubspaceSystem
end
section
open SubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def levelSubspace (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  matrixSupSubspace (castIntMatrix K v) fun i ↦ (y i).step (a - β i)

theorem matrixFiltrationIntegrand_eq_val_sub (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    matrixFiltrationIntegrand v y β a = subspaceRank (levelSubspace v y β a) - if a < 0 then (card ρ : ℝ) else 0 := by
  rw [matrixFiltrationIntegrand, matrixSpanSubspace_eq_matrixSup]
  rfl
theorem levelSubspace_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (levelSubspace v y β) :=
  fun _ _ _ ↦ monomial_span_mono _ fun i ↦ (y i).anti (by linarith)
theorem step_col_defect_le_levelSubspace (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).localFiltrationBoxDefect (fun j ↦ (v j i : K)) ≤ levelSubspace v y β a :=
  col_defect_le_int_comb (M := M.toSubspaceSystem) (castIntMatrix K v) (fun i ↦ (y i).step (a - β i)) i
open intervalIntegral in
/-- Bounds a convex subgradient coordinate by an antitone majorant of the shifted rank increment. -/
theorem subgrad_le_of_step_shift_bound [DecidableEq ρ] (hm : M.totalValuation = 1) {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (hSubgradBound : ∀ β', matrixFiltrationDegree v y β + ∑ i, sh i * (β' i - β i) ≤ matrixFiltrationDegree v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (hNonnegativeOrCompatible : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).localFiltrationBoxDefect (fun j ↦ (v j k : K)) ≤ levelSubspace v y β a)
    (h₂ : ∀ a, c < a → subspaceRank
      (levelSubspace v y β a ⊔ ((y k).step (a - δ - β k)).localFiltrationBoxDefect fun j ↦ (v j k : K)) -
      subspaceRank (levelSubspace v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := β + Pi.single k δ with hβ'
  have hs a : subspaceRank (levelSubspace v y β' a) ≤
      subspaceRank (levelSubspace v y β a ⊔ ((y k).step (a - δ - β k)).localFiltrationBoxDefect fun j ↦ (v j k : K)) :=
    strictMono_subspace_rank.monotone <| monomial_span_le_of_forall_map_le fun i ↦ by
      rcases eq_or_ne i k with rfl | hi
      · rw [show a - β' i = a - δ - β i by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]; exact le_sup_right
      · exact le_sup_of_le_left (by simpa [hβ', hi] using step_col_defect_le_levelSubspace v y β a i)
  have I := matrixFiltrationIntegrand_integrable hm statusFlagWeight y
  have J := (I β').sub (I β)
  have hi : ∫ a, (matrixFiltrationIntegrand v y β' - matrixFiltrationIntegrand v y β) a ≤ δ * g (c - δ) := by
    rw [← integral_add_compl (s := Iic c) measurableSet_Iic J, compl_Iic]
    refine add_le_of_nonpos_of_le (setIntegral_nonpos measurableSet_Iic fun a ha ↦ ?_) (le_of_tendsto
      (intervalIntegral_tendsto_integral_Ioi c J.integrableOn tendsto_id) (eventually_atTop.2 ⟨c, fun T hT ↦ ?_⟩))
    · simp only [Pi.sub_apply, matrixFiltrationIntegrand_eq_val_sub]; linarith [sup_eq_left.2 (h₁ a ha) ▸ hs a]
    have hgs : IntervalIntegrable (fun a ↦ g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab ↦ sub_le_sub_right hab δ).intervalIntegrable
    refine (integral_mono_on_of_le_Ioo hT J.intervalIntegrable (hgs.sub hg.intervalIntegrable) fun a ha ↦ by
      simp only [Pi.sub_apply, matrixFiltrationIntegrand_eq_val_sub]; linarith [hs a, h₂ a ha.1]).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable, intervalIntegral.integral_comp_sub_right g δ,
      integral_interval_sub_interval_comm hg.intervalIntegrable hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := integral_mono_on (μ := volume) (sub_le_self c hδ.le)
      hg.intervalIntegrable intervalIntegrable_const fun a ha ↦ hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [integral_nonneg (μ := volume) (sub_le_self T hδ.le) fun a _ ↦ hNonnegativeOrCompatible a]
  rw [integral_sub' (I β') (I β)] at hi
  have := hSubgradBound β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold matrixFiltrationDegree at this
  exact le_of_mul_le_mul_right (by linarith) hδ
/-- Ascending chain of subspaces from a box of filtration steps to ⊤ by adjoining columns of v. -/
structure SubspaceSpanChain [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = matrixSupSubspace 1 fun j ↦ (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ localFiltrationBoxDefect (fun j ↦ (v j i : K)) ⊤
  last : S n = ⊤

/-- Filtration column vector pairing ξ-scaled base filtrations with zero filtrations on matrix columns. -/
def scaledFiltrationCols (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j ↦ ξ • y j) fun _ ↦ 0

/-- Shift vector pairing negatively scaled base levels with stepped column shifts -ϑ(i+1). -/
def scaledShiftCols (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j ↦ -(ξ * b j)) fun i ↦ -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem hasStdBasisCols_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    HasStdBasisCols (fromCols (1 : Matrix ρ ρ ℤ) v) :=
  fun j ↦ ⟨.inl j, fun j' ↦ by simp [one_apply]⟩
namespace SubspaceSpanChain
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : SubspaceSpanChain y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hStepNonneg : 0 < ϑ)
include h

theorem chain_step_le_succ (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.chain_step_le_succ ⟨m, by omega⟩)
theorem col_defect_top_le_chain_succ (i : Fin n) : localFiltrationBoxDefect (fun j ↦ (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_chain_rank_increments_eq_card (hm : M.totalValuation = 1) :
    ∑ k, Sum.elim (fun j ↦ subspaceRank ((y j).step (b j)))
      (fun i : Fin n ↦ subspaceRank (S (i + 1)) - subspaceRank (S i)) k = card ρ := by
  have e := sum_range_sub (fun i ↦ subspaceRank (S i)) n
  rw [h.last, rank_top_eq_card_mul_system_rank, hm, mul_one, h.zero, rank_int_comb_one_eq_sum, ← Fin.sum_univ_eq_sum_range] at e
  simp only [sum_sum_type, elim_inl, elim_inr]
  linarith
include hξ hStepNonneg

theorem chain_le_levelSubspace_of_le_neg {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ levelSubspace (fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (monomial_span_le_of_forall_map_le fun j ↦ ?_)
    have hj := step_col_defect_le_levelSubspace (.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inl j)
    simp [one_apply, scaledFiltrationCols, scaledShiftCols, smul_filtration_step hξ] at hj ha ⊢
    refine (subspace_vector_image_mono _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith
  | succ m ih =>
    refine (h.succ ⟨m, hk⟩).le.trans (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := step_col_defect_le_levelSubspace (.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inr ⟨m, hk⟩)
    rw [show scaledFiltrationCols n y ξ (.inr ⟨m, hk⟩) = 0 from rfl, zero_filtration_step, if_pos] at hc
    · exact hc
    simp only [scaledShiftCols, elim_inr]; push_cast at ha ⊢; linarith
variable (hm : M.totalValuation = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hSubgradBound : ∀ β', matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) +
      ∑ i, sh i * (β' i - scaledShiftCols n b ξ ϑ i) ≤
    matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n y ξ) β')
include hm hSubgradBound

theorem subgrad_right_le_chain_rank_diff (i : Fin n) : sh (.inr i) ≤ subspaceRank (S (i + 1)) - subspaceRank (S i) := by
  have hD0 := strictMono_subspace_rank.monotone (h.chain_step_le_succ i)
  refine (subgrad_le_of_step_shift_bound
    (g := fun a ↦ if a ≤ -(ϑ * ((i : ℕ) + 1)) then subspaceRank (S (i + 1)) - subspaceRank (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (hasStdBasisCols_fromCols_one v) hSubgradBound (.inr i)
    (fun a a' _ ↦ by beta_reduce; split_ifs <;> linarith)
    (fun a ↦ by split_ifs <;> linarith)
    hStepNonneg (fun a ha ↦ (subspace_vector_image_mono _ le_top).trans ((h.col_defect_top_le_chain_succ i).trans
      (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg i.isLt (by push_cast; linarith)))) fun a ha ↦ ?_).trans
    (by simp [hStepNonneg.le])
  rw [if_neg (not_le.2 ha), sub_zero]
  split_ifs with ha'
  · exact (sub_le_sub_right (strictMono_subspace_rank.monotone (sup_le_sup_left (subspace_vector_image_mono _ le_top) _)) _).trans
      ((rank_sup_diff_le_of_le (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg i.isLt.le (by linarith)) (localFiltrationBoxDefect (fun j ↦ (v j i : K)) ⊤)).trans_eq (by rw [h.succ]))
  · rw [show scaledFiltrationCols n y ξ (.inr i) = 0 from rfl, zero_filtration_step,
      if_neg (not_le.2 (by simp only [scaledShiftCols, elim_inr]; linarith))]
    simp [localFiltrationBoxDefect]
theorem subgrad_left_le_shifted_step_rank (j : ρ) : sh (.inl j) ≤ subspaceRank ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (subgrad_le_of_step_shift_bound (g := fun a ↦ subspaceRank ((y j).step ((a - scaledShiftCols n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (hasStdBasisCols_fromCols_one v) hSubgradBound (.inl j)
    (fun a a' hLevelLe ↦ strictMono_subspace_rank.monotone ((y j).anti (by gcongr)))
    (fun a ↦ subspace_rank_nonneg _) one_pos
    (fun a ha ↦ le_top.trans (h.last.symm.le.trans (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg le_rfl ha)))
    fun a _ ↦ ?_).trans
    (le_of_eq ?_)
  · have hb := step_col_defect_le_levelSubspace (.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inl j)
    simp only [scaledFiltrationCols, elim_inl, smul_filtration_step hξ] at hb ⊢
    exact rank_sup_col_defect_diff_le _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [scaledShiftCols, elim_inl]
    field_simp
    ring
end SubspaceSpanChain

theorem tendsto_step_rank_sub_exp_neg (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ subspaceRank (y.step (b - c / exp t))) atTop
      (𝓝 (subspaceRank (y.step b))) :=
  (y.tendsto_val_step_nhdsWithin_left b).comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_exp_atTop),
    .of_forall fun t ↦ sub_lt_self b (div_pos hc (exp_pos t))⟩)
end
section
open SubspaceSystem ClosedSubspaceSystem ENNReal
section Closed
variable {T : ClosedSubspaceSystem} {ρ : Type} [Fintype ρ]

theorem col_defect_mem_C (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.localFiltrationBoxDefect v ∈ T.C ρ :=
  T.map_mem_closed _ U h
theorem base_pow_mem_closed : T.o ∈ T.C Unit :=
  ClosedSubspaceSystem.subspace_pow_unit_eq T.o ▸ ClosedSubspaceSystem.base_pow_mem_closed
theorem approx_tensor_pow_col_defect_comm (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.approx_tensor_pow t (U.localFiltrationBoxDefect v) = (T.approx_tensor_pow t U).localFiltrationBoxDefect v :=
  shift_map_closed t _ h
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ univ.sup fun i : Fin n ↦ T.approx_tensor_pow (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.approx_tensor_pow (ϑ * (n + 1)) (T.o.pow ρ)

/-- Telescopes prime-local cutoff defects along an ascending chain of pure subspaces. -/
theorem sum_rel_chain_cutoff_le_rel_low {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.IsSaturatedSubspace (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (hColLeChainSucc : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hStepNonneg : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.approx_tensor_pow (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.truncateAtLevel ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ _ := ClosedSubspaceSystem.base_pow_mem_closed
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k ↦
      low (P 0) V ϑ ⊔ (range k).sup fun j ↦ T.approx_tensor_pow (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs (k : ℕ) : F (k + 1) = F k ⊔ T.approx_tensor_pow (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := by
    simp only [hF, range_add_one, sup_insert]
    ac_rfl
  refine (sum_le_sum (g := fun i : Fin n ↦ T.rel (F (i + 1)) (F i)) fun i _ ↦ ?_).trans ?_
  · have hi : (i : ℕ) < n := i.2
    have : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    have hP' := (hP (i + 1)).1
    have h := (T.C ρ).sup_mem (hP i).1 (hV i)
    rw [ClosedSubspaceSystem.truncateAtLevel, ← rel_shift_closed_eq (ϑ * ((i : ℕ) + 1)) hP' ((T.C ρ).sup_mem h (T.shift_mem_closed ϑ _ ho)),
      shift_sup_closed _ h (T.shift_mem_closed ϑ _ ho), shift_sup_closed _ (hP i).1 (hV i), ← shift_add_closed _ ϑ ho, sup_assoc, hFs,
      sup_comm (F _), T.rel_sup_right_eq, ← (hP i).2.2 _ (by positivity), inf_comm (P i), inf_sup_assoc_of_le (P i)
      (sup_le ((shift_le_shift_iff_closed _ (hV i) ho).2 ((hColLeChainSucc i).trans (hP _).2.1)) (shift_anti_closed (by linarith) ho))]
    refine (T.rel_eq_of_inf_eq ((inf_assoc _ _ _).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2
      ((shift_le_shift_iff_closed _ hP' ho).2 (hP _).2.1))))).trans_le (T.rel_le_rel_of_right_ge _ ?_)
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le))
      (Finset.sup_le fun j _ ↦ ?_)) (le_sup_of_le_right (le_sup_of_le_right (shift_anti_closed (by nlinarith) ho))))
      (Finset.sup_le fun j hj ↦ le_sup_of_le_left ((T.shift_le_self_of_nonneg _ (by positivity) _ (hP _).1).trans
        (mono _ _ (mem_range.1 hj) hi.le)))
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · exact le_sup_of_le_left ((T.shift_le_self_of_nonneg _ (by positivity) _ (hV j)).trans ((hColLeChainSucc j).trans (mono _ _ h hi.le)))
    · obtain rfl : j = i := Fin.ext h
      exact le_sup_of_le_right le_sup_left
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact le_sup_of_le_right (le_sup_of_le_right (((shift_le_shift_iff_closed _ (hV j) ho).2
        ((hColLeChainSucc j).trans (hP _).2.1)).trans (shift_anti_closed (by nlinarith) ho)))
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.rel (F (i + 1)) (F i)) n, sum_rel_monotone_chain_eq_telescope _
    (monotone_nat_of_le_succ fun k ↦ le_sup_left.trans (hFs k).ge) n, show F 0 = low (P 0) V ϑ by simp [hF], ← T.rel_sup_right_eq B]
  exact T.rel_le_rel_of_left_le (by rw [hF]; exact sup_le le_sup_right (Finset.sup_le fun j hj ↦
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (mem_range.1 hj)))) _
theorem col_defect_loc_le_loc_col_defect {M : RankedSubspaceSystem.{0} ℚ} (b : SaturatedSubspaceEmbedding M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.localSubspaceOrderHom U).localFiltrationBoxDefect v ≤ b.localSubspaceOrderHom (U.localFiltrationBoxDefect fun j ↦ (v j : ℚ)) :=
  b.map (of fun j _ ↦ v j) U
end Closed

variable {Z : ShuktaConstructionData} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem global_val_eq_int_matrix_degree {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) :
    Z.J s = matrixFiltrationDegree s.v (fun i ↦ Z.F (s.x i)) s.β :=
  ((integralDegreeFunctional_eq_degree Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem exists_lub_of_parametric_range {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.approx_tensor_pow (-a) (D.localizationMorphism.localSubspaceOrderHom (levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (matrixSupSubspace s.v fun i ↦ D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have pure (a) := D.localizationMorphism.pure (levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β a)
  have rk (b) : D.R.T.endomorphismRank (D.localizationMorphism.localSubspaceOrderHom (levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β b)) -
      (if b < 0 then (card ρ : ℝ) else 0) = matrixFiltrationIntegrand s.v (fun i ↦ Z.F (s.x i)) s.β b := by
    rw [matrixFiltrationIntegrand_eq_val_sub, (pure b).2]
  obtain ⟨n, hn, sup, e⟩ := exists_lattice_closedSup_integral (fun a ↦ (pure a).1)
    (D.localizationMorphism.localSubspaceOrderHom.monotone.comp_antitone (levelSubspace_antitone _ _ _))
    (by simpa only [rk] using matrixFiltrationIntegrand_integrable Z.rep.mass hs.2 (fun i ↦ Z.F (s.x i)) s.β)
  have hC := D.R.T.lattice_le_closed ρ hn
  refine ⟨n, fun a ↦ sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have le : matrixSupSubspace s.v (fun i ↦ D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) ≤ n := monomial_span_le_of_forall_map_le fun i ↦ by
    have csup := D.R.unitSubspace_is_sup_shifted_limitStep isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) (hs.1 i)
    simp only [← D.loc_step_eq_limit _ _ (hs.1 i)] at csup
    have hn' := D.R.T.shift_mem_closed (s.β i) n hC
    rw [← approx_tensor_pow_col_defect_comm _ _ csup.1, ← shift_zero_closed hC, ← neg_add_cancel (s.β i), shift_add_closed _ _ hC,
      shift_le_shift_iff_closed _ (col_defect_mem_C _ csup.1) hn']
    refine subspace_map_le_iff_le_pullback.2 ((csup.2.2 _ (D.R.T.inf_comap_mem_closed _ _ csup.1 _ hn')
      (forall_mem_range.2 fun b ↦ le_inf (csup.2.1 _ ⟨b, rfl⟩) (subspace_map_le_iff_le_pullback.1 ?_))).trans inf_le_right)
    have h := col_defect_mem_C (fun j ↦ s.v j i) (D.localizationMorphism.pure ((Z.F (s.x i)).step b)).1.1
    change (D.R.T.approx_tensor_pow (-b) _).localFiltrationBoxDefect (fun j ↦ s.v j i) ≤ _
    rw [← approx_tensor_pow_col_defect_comm _ _ (D.localizationMorphism.pure _).1.1, show -b = s.β i + -(b + s.β i) by ring,
      shift_add_closed _ _ h, shift_le_shift_iff_closed _ (D.R.T.shift_mem_closed _ _ h) hC]
    refine ((shift_le_shift_iff_closed _ h (pure _).1.1).2 ((col_defect_loc_le_loc_col_defect D.localizationMorphism _ _).trans
      (D.localizationMorphism.localSubspaceOrderHom.monotone ?_))).trans (sup.2.1 _ ⟨_, rfl⟩)
    simpa only [add_sub_cancel_right] using step_col_defect_le_levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β (b + s.β i) i
  have hM := D.R.T.toShiftedLatticeSystem.matrixSupSubspace_mem_lattice (full_col_rank_of_unit_cols hs.2)
    fun i ↦ shift_mem_lattice (-s.β i) (D.R.mem_unit_sublattice (hs.1 i))
  have e' := signedRelRank_eq_defect_sub hn hM
  rw [signedRelRank, D.R.T.rel_eq_zero_of_le le, toReal_zero, sub_zero, D.R.value s hs,
    e.trans ((integral_congr_ae (.of_forall rk)).trans (global_val_eq_int_matrix_degree hs).symm)] at e'
  rw [← e', ofReal_toReal (ne_top_of_le_ne_top (add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ hM).2⟩)
    (D.R.T.rel_triangle_bound _ _ _))]
end
section
open ENNReal
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem continuous_matrix_entropy_bound : Continuous (weightedLogEntropy v) := by
  unfold weightedLogEntropy
  fun_prop
/-- Compact polytope of nonnegative row-stochastic matrices supported on v with column sums bounded by sh. -/
def admissibleWeightSet (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧
    ∀ i, ∑ j, w j i ≤ sh i}

theorem isClosed_admissibleWeightSet (sh : κ → ℝ) : IsClosed (admissibleWeightSet v sh) := by
  simp only [admissibleWeightSet, setOf_and, setOf_forall]
  repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro) | (apply isClosed_le <;> fun_prop) | (apply isClosed_eq <;> fun_prop)
theorem isCompact_admissibleWeightSet (sh : κ → ℝ) : IsCompact (admissibleWeightSet v sh) :=
  (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_admissibleWeightSet v sh) fun w hw j _ i _ ↦ ⟨hw.1 j i,
    (single_le_sum (fun i _ ↦ hw.1 j i) (mem_univ i)).trans (hw.2.2.1 j).le⟩
variable {v}

theorem mem_admissibleWeightSet_of_le {sh upperBoundVec : κ → ℝ} {w : Matrix ρ κ ℝ} (h : IsTransportWeight v sh w)
    (le : ∀ i, sh i ≤ upperBoundVec i) :
    w ∈ admissibleWeightSet v upperBoundVec :=
  ⟨h.nonneg, h.supp, h.row, fun i ↦ (h.col i).trans_le (le i)⟩
/-- Compactness extraction of an admissible weight matrix bounding a family of defect values by entropy. -/
theorem exists_admissible_weight_entropy_sup {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ card ρ)
    (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ admissibleWeightSet v fun i ↦ sh i + ε,
      d a ≤ ENNReal.ofReal (weightedLogEntropy v w) + ENNReal.ofReal ε) :
    ∃ w, IsTransportWeight v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (weightedLogEntropy v w) := by
  have key (a) : ∃ w ∈ admissibleWeightSet v sh, d a ≤ ENNReal.ofReal (weightedLogEntropy v w) := by
    let t (n : ℕ) := admissibleWeightSet v (fun i ↦ sh i + 1 / ((n : ℝ) + 1)) ∩
      {w | d a ≤ ENNReal.ofReal (weightedLogEntropy v w) + ENNReal.ofReal (1 / ((n : ℝ) + 1))}
    have hClosedApproxSet (n) : IsClosed (t n) := (isClosed_admissibleWeightSet v _).inter (isClosed_le
      continuous_const ((continuous_ofReal.comp (continuous_matrix_entropy_bound v)).add continuous_const))
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n w ⟨⟨h0, h1, h2, h3⟩, h4⟩ ↦ have hle := Nat.one_div_le_one_div (α := ℝ) n.le_succ
        ⟨⟨h0, h1, h2, fun i ↦ (h3 i).trans (by linarith)⟩,
        h4.trans (add_le_add le_rfl (ofReal_le_ofReal hle))⟩)
      (fun n ↦ h a _ (by positivity))
      ((isCompact_admissibleWeightSet v _).of_isClosed_subset (hClosedApproxSet 0) inter_subset_left) hClosedApproxSet
    rw [mem_iInter] at hw
    refine ⟨w, ⟨(hw 0).1.1, (hw 0).1.2.1, (hw 0).1.2.2.1, fun i ↦ ?_⟩,
      le_of_forall_pos_le_add fun δ hδ _ ↦ ?_⟩
    · exact le_of_forall_pos_lt_add fun ε hε ↦ (exists_nat_one_div_lt hε).elim fun n hn ↦ ((hw n).1.2.2.2 i).trans_lt (by linarith)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
      exact (hw n).2.trans (add_le_add le_rfl
        ((ofReal_le_ofReal hn.le).trans ofReal_coe_nnreal.le))
  obtain ⟨w, hw, hmax⟩ := (isCompact_admissibleWeightSet v sh).exists_isMaxOn ⟨_, (key (Classical.arbitrary A)).choose_spec.1⟩
    (continuous_matrix_entropy_bound v).continuousOn
  refine ⟨w, ⟨hw.1, hw.2.1, hw.2.2.1, fun i ↦ (sum_eq_sum_iff_of_le fun i _ ↦ hw.2.2.2 i).1
    (le_antisymm (sum_le_sum fun i _ ↦ hw.2.2.2 i) ?_) i (mem_univ i)⟩, fun a ↦ ?_⟩
  · rw [sum_comm]
    simpa [hw.2.2.1] using hs
  exact (key a).elim fun u ⟨hu, hd⟩ ↦ hd.trans (ofReal_le_ofReal (hmax hu))
end
open SubspaceSystem
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def presentedSubspaceSystem (x : ρ → IndexedPartitionFiltration RichIndex) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    FiltrationMatrixInput RichIndex ρ (ρ ⊕ Fin n) :=
  ⟨fromCols 1 v, Sum.elim (fun j ↦ (x j).scaleFiltration ξ) fun _ ↦ inducedConstruction, scaledShiftCols n b ξ ϑ⟩

/-- Exponential of a real number packaged as a nonnegative real. -/
def expNNReal (t : ℝ) : ℝ≥0 := ⟨exp t, (exp_pos t).le⟩

theorem expNNReal_ne_zero (t : ℝ) : expNNReal t ≠ 0 := NNReal.coe_ne_zero.1 (exp_pos t).ne'

variable {Z : ShuktaConstructionData} {x : ρ → IndexedPartitionFiltration RichIndex} (hx : ∀ j, (x j).HasFiniteFiltrationSupport) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} {ϑ : ℝ}

include hx in
theorem realization_chainInput_eq_scaledCols (t : ℝ) :
    (fun i ↦ Z.F ((presentedSubspaceSystem x b v (exp t) ϑ).x i)) = scaledFiltrationCols n (fun j ↦ Z.F (x j)) (expNNReal t) :=
  funext fun | .inl j => Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model (hx j) (expNNReal_ne_zero t) | .inr _ => Z.rep.zero
section Local
variable {ℓ : ℕ} (D : Z.PrimeLocalData ℓ)

/-- Sum of prime-local cutoff index defects along a subspace span chain at parameter ϑ. -/
def shiftedChainDefectSum (D : Z.PrimeLocalData ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.localizationMorphism.localSubspaceOrderHom (S (i + 1)))
    (D.R.T.truncateAtLevel ϑ (D.localizationMorphism.localSubspaceOrderHom (S i) ⊔ localFiltrationBoxDefect (fun j ↦ v j i) D.R.T.o))

/-- Sum of prime-local cutoff defects between approximating steps and limiting steps at time t. -/
def approxStepDefectSum (D : Z.PrimeLocalData ℓ) (x : ρ → IndexedPartitionFiltration RichIndex) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.approxStep (x j) (b j) t) (D.R.T.truncateAtLevel φ (D.R.upperRayWithBot (x j) (b j)))

theorem tendsto_shiftedChainDefectSum_atTop : Tendsto (shiftedChainDefectSum D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.localizationMorphism.localSubspaceOrderHom (S (i + 1)))
    (D.localizationMorphism.localSubspaceOrderHom (S i) ⊔ localFiltrationBoxDefect (fun j ↦ v j i) D.R.T.o))) :=
  tendsto_finsetSum _ fun i _ ↦ (ClosedSubspaceSystem.tendsto_rel_truncateAtLevel (D.localizationMorphism.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.localizationMorphism.pure _).1.1
    (col_defect_mem_C _ base_pow_mem_closed))).congr fun φ ↦ by
      rw [ClosedSubspaceSystem.truncateAtLevel, sup_comm]
      exact D.R.T.rel_sup_eq_of_le le_sup_right _
end Local

end AdelicEntropyBound
section
open AdelicEntropyBound SubspaceSystem
/-- Establishes the adelic log-weighted prime sum entropy bound for any generating subspace span chain. -/
theorem ShuktaConstructionData.exists_adelic_chain_entropy_bound (Z : ShuktaConstructionData) (D : ∀ ℓ : Nat.Primes, Z.PrimeLocalData ℓ) {ρ : Type} [Fintype ρ]
    [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.toFilteredSubspaceSystem2.generatingFiltrationSteps) (h0 : S 0 = PolynomialFiltrations.coordinateProduct U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, IsTransportWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => RankedSubspaceSystem.subspaceRank (U j)) fun i : Fin n => RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n,
        (D ℓ).R.T.rel ((D ℓ).localizationMorphism.localSubspaceOrderHom (S (i + 1)))
        ((D ℓ).localizationMorphism.localSubspaceOrderHom (S i) ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx hxb using hU
  obtain rfl : U = fun j ↦ (Z.F (x j)).step (b j) := funext hxb
  have h : SubspaceSpanChain (fun j ↦ Z.F (x j)) b v S := ⟨h0.trans (box_subspace_eq_int_comb_one _), hS, hn⟩
  obtain ⟨w, hw, hd⟩ := exists_admissible_weight_entropy_sup (v := fromCols 1 v) (h.sum_chain_rank_increments_eq_card Z.rep.mass).le
    (fun a : Finset Nat.Primes × ℝ ↦ ∑ ℓ ∈ a.1, ENNReal.ofReal (log ℓ) * shiftedChainDefectSum (D ℓ) v S (exp a.2)) fun a ε hε ↦ by
    obtain ⟨P, θ⟩ := a
    have hStepNonneg := exp_pos θ
    generalize exp θ = ϑ at hStepNonneg ⊢
    have hε₂ := half_pos hε
    obtain ⟨t, ht₁, ht₂⟩ := (((tendsto_order.1 (tendsto_finsetSum P fun ℓ _ ↦ ENNReal.Tendsto.const_mul
      (tendsto_finsetSum univ fun j _ ↦ (ClosedSubspaceSystem.closedInf_spec_antitone_curve (fun t ↦ ((D ℓ).R.T.C Unit).inf_mem base_pow_mem_closed
        ((D ℓ).R.T.shift_mem_closed _ _ ((D ℓ).R.mem _ (isAdmissibleClass_finiteSupport.scale (hx j) (exp_pos t)))))
        ((D ℓ).R.approxStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime ℓ.2).degree_bounds_at_two_thousand
          (Z.prime_delta_has_gaussian_pair_formula ℓ.2 (D ℓ).R) (hx j) (b j))).2 (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top))).2
        (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)).and (eventually_all.2 fun j ↦ (tendsto_order.1
      (tendsto_step_rank_sub_exp_neg (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
        (lt_add_of_pos_right _ hε))).exists
    set s := presentedSubspaceSystem x b v (exp t) ϑ
    have hs : s.IsAdmissibleInput HasFiniteFiltrationSupport :=
      ⟨fun | .inl j => isAdmissibleClass_finiteSupport.scale (hx j) (exp_pos t) | .inr _ => isAdmissibleClass_finiteSupport.zero, hasStdBasisCols_fromCols_one v⟩
    obtain ⟨sh, w, hSubgradBound, hw, hAdelicStarBound⟩ := Z.model.primeDefectBounds.star s hs (P.map (.subtype _))
      (fun _ hℓ ↦ (mem_map.1 hℓ).elim fun p hp ↦ hp.2 ▸ p.2) (ε / 2) hε₂
    have hScaledSubgrad β' : matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n (fun j ↦ Z.F (x j)) (expNNReal t))
        (scaledShiftCols n b (expNNReal t) ϑ) + ∑ i, sh i * (β' i - scaledShiftCols n b (expNNReal t) ϑ i) ≤
          matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n (fun j ↦ Z.F (x j)) (expNNReal t)) β' := by
      have e := hSubgradBound β'
      dsimp only at e
      rw [global_val_eq_int_matrix_degree hs, global_val_eq_int_matrix_degree (s := s.withShifts β') hs] at e
      rw [← realization_chainInput_eq_scaledCols hx t]
      exact e
    refine ⟨w, mem_admissibleWeightSet_of_le hw fun
      | .inl j => (h.subgrad_left_le_shifted_step_rank (expNNReal_ne_zero t) hStepNonneg Z.rep.mass hScaledSubgrad j).trans (ht₂ j).le
      | .inr i => (h.subgrad_right_le_chain_rank_diff (expNNReal_ne_zero t) hStepNonneg Z.rep.mass hScaledSubgrad i).trans (le_add_of_nonneg_right hε.le), ?_⟩
    calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ∑ ℓ ∈ P, ENNReal.ofReal (log ℓ) * approxStepDefectSum (D ℓ) x b (ϑ * (n + 1)) t := by
          rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ ↦ mul_nonneg
            (log_natCast_nonneg _) (sub_nonneg.2 (Z.model.primeDefectBounds.le ℓ ℓ.2 _ hs)),
            ← sum_add_distrib]
          refine sum_le_sum fun ℓ _ ↦ ?_
          rw [ENNReal.ofReal_mul (log_natCast_nonneg _), ← mul_add]
          gcongr
          generalize D ℓ = D
          obtain ⟨B, hUniformUpperOrConvexity, hB⟩ := exists_lub_of_parametric_range ℓ.2 D hs
          rw [realization_chainInput_eq_scaledCols hx t] at hUniformUpperOrConvexity
          have hLocChainPure k := (D.localizationMorphism.pure (S k)).1
          refine (sum_rel_chain_cutoff_le_rel_low hLocChainPure (fun i k hik hk ↦ D.localizationMorphism.localSubspaceOrderHom.monotone (h.mono hik hk))
            (fun _ ↦ col_defect_mem_C _ base_pow_mem_closed)
            (fun i ↦ by
              rw [← ClosedSubspaceSystem.subspace_pow_unit_eq D.R.T.o, ← D.localizationMorphism.local_subspace_map_top Z.rep.mass]
              exact (col_defect_loc_le_loc_col_defect D.localizationMorphism _ _).trans (D.localizationMorphism.localSubspaceOrderHom.monotone (h.col_defect_top_le_chain_succ i))) hStepNonneg.le
            (fun k hk ↦ by
              refine le_inf ?_ ((D.R.T.shift_le_self_of_nonneg _ (by positivity) _ (hLocChainPure k).1).trans (hLocChainPure k).2.1)
              have hk₁ := hUniformUpperOrConvexity (-(ϑ * k))
              rw [neg_neg] at hk₁
              refine le_trans ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (hLocChainPure k).1 (D.localizationMorphism.pure _).1.1).2
                (D.localizationMorphism.localSubspaceOrderHom.monotone (h.chain_le_levelSubspace_of_le_neg (expNNReal_ne_zero t) hStepNonneg hk le_rfl))) hk₁)).trans ((D.R.T.rel_triangle_bound _ _ _).trans
            (add_le_add ((RelativeRankTheory.rel_inf_inf_le _ _ _ _).trans hB.le) ?_))
          set A₁ := matrixSupSubspace (1 : Matrix ρ ρ ℤ) fun j ↦
            D.R.T.approx_tensor_pow (exp t * b j) (D.R.U ((x j).scaleFiltration (exp t))) with hA₁
          set A₂ := matrixSupSubspace v fun i : Fin n ↦ D.R.T.approx_tensor_pow (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
          set L := low (D.localizationMorphism.localSubspaceOrderHom (S 0)) (fun i : Fin n ↦ localFiltrationBoxDefect (fun j ↦ v j i) D.R.T.o) ϑ
          have hColPartLeOPow : A₂ ≤ D.R.T.o.pow ρ := monomial_span_le_of_forall_map_le fun i ↦ (vector_image_le_coordinate_pow _ _).trans
            ((ClosedSubspaceSystem.shift_pow_closed _ base_pow_mem_closed).symm.le.trans (D.R.T.shift_le_self_of_nonneg _ (by positivity) _ ClosedSubspaceSystem.base_pow_mem_closed))
          have hColPartLeLow : A₂ ≤ L := monomial_span_le_of_forall_map_le fun i ↦ by
            rw [← approx_tensor_pow_col_defect_comm _ _ base_pow_mem_closed]
            exact le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le (mem_univ i) le_rfl))
          calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
                congr 2
                refine (AdelicEntropyBound.matrixSup_fromCols_elim _ _ _).trans ?_
                simp [s, hA₁, hA₂, presentedSubspaceSystem, scaledShiftCols, D.R.U_zero]
            _ = D.R.T.rel (matrixSupSubspace 1 fun j ↦ D.R.approxStep (x j) (b j) t) L := by
                rw [sup_comm, sup_inf_assoc_of_le _ hColPartLeOPow, D.R.T.rel_sup_eq_of_le hColPartLeLow, hA₁, int_comb_one_inf_pow_eq]
                rfl
            _ ≤ _ := (AdelicEntropyBound.rel_int_comb_le_sum_rel _ _ _ _).trans (sum_le_sum fun j _ ↦ by
                refine (D.R.T.rel_le_rel_of_right_ge _ ?_).trans
                  ((D.R.T.rel_map_map_eq_rel_sup_kernel _ _ _).trans_le
                    (D.R.T.rel_le_rel_of_right_ge _ le_sup_left))
                rw [ClosedSubspaceSystem.truncateAtLevel, subspace_map_sup]
                refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
                · rw [← D.loc_step_eq_limit _ _ (hx j)]
                  refine (col_defect_loc_le_loc_col_defect D.localizationMorphism (fun j' ↦ (1 : Matrix ρ ρ ℤ) j' j) _).trans
                    (D.localizationMorphism.localSubspaceOrderHom.monotone ?_)
                  rw [h.zero]
                  simpa [one_apply] using
                    col_defect_le_int_comb (1 : Matrix ρ ρ ℚ) (fun j ↦ (Z.F (x j)).step (b j)) j
                · rw [ClosedSubspaceSystem.subspace_pow_unit_eq, ClosedSubspaceSystem.shift_pow_closed _ base_pow_mem_closed]
                  exact vector_image_le_coordinate_pow _ _)
      _ ≤ ENNReal.ofReal (weightedLogEntropy _ w + ε / 2) +
          ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
            ((sum_map P (.subtype _) fun ℓ : ℕ ↦ log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
              hAdelicStarBound)) ht₁.le
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
          rfl
  exact ⟨w, hw, ENNReal.tsum_eq_iSup_sum ▸ iSup_le fun P ↦ le_of_tendsto' (tendsto_finsetSum P fun ℓ _ ↦ ENNReal.Tendsto.const_mul
    ((tendsto_shiftedChainDefectSum_atTop (D ℓ)).comp tendsto_exp_atTop) (.inr ENNReal.ofReal_ne_top))
    fun t ↦ hd (P, t)⟩
end
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] (y y' : ValuedFiltration L)
theorem filtration_mean_modular : (y ⊔ y').slopeMoment + (y ⊓ y').slopeMoment = y.slopeMoment + y'.slopeMoment := by
  simp only [slope_moment_eq_integral_strict_center, ← integral_add (integrable_val_step_sub_strict_baseline _) (integrable_val_step_sub_strict_baseline _)]
  congr 1 with a; simp only [step_sup_filtrations, step_inf_filtrations]; linarith [ContinuousValuedLattice.val_sup_add_val_inf (y.step a) (y'.step a)]

theorem filtration_sup_inf_zero_distrib : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [step_inf_filtrations, step_sup_filtrations, zero_filtration_step]; split_ifs <;> simp
end ValuedFiltration

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem defect_sup_add_inf (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.integerMatrixDegreeDefect (S ⊔ S') + T.integerMatrixDegreeDefect (S ⊓ S') = T.integerMatrixDegreeDefect S + T.integerMatrixDegreeDefect S' :=
  T.toShiftedLatticeSystem.defect_sup_add_inf ⟨S, hS⟩ ⟨S', hS'⟩

private theorem origin_mem_unit_lattice : T.o ∈ T.L Unit := by simpa only [ClosedSubspaceSystem.subspace_pow_unit_eq] using T.base_pow_mem_lattice Unit
private theorem defect_base_pow_eq_zero : T.integerMatrixDegreeDefect T.o = 0 := by simpa only [ClosedSubspaceSystem.subspace_pow_unit_eq] using T.toShiftedLatticeSystem.defect_base_pow_eq_zero Unit
end ClosedSubspaceSystem

namespace SaturatedSubspaceEmbedding
open ClosedSubspaceSystem
variable {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T)

private theorem local_subspace_mem_closed (S : M.Sub Unit) : b.localSubspaceOrderHom S ∈ T.C Unit := (b.pure S).1.1
private theorem local_subspace_le_base (S : M.Sub Unit) : b.localSubspaceOrderHom S ≤ T.o := (b.pure S).1.2.1.trans_eq (ClosedSubspaceSystem.subspace_pow_unit_eq _)

def IsShiftedFiltrationSup (y : M.F) (n : T.Sub Unit) : Prop := T.IsClosedSup (range fun β ↦ T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem IsShiftedFiltrationSup.mono (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((shift_le_shift_iff_closed _ (b.local_subspace_mem_closed _) (b.local_subspace_mem_closed _)).2 (b.localSubspaceOrderHom.mono (le β))).trans (h'.2.1 _ ⟨β, rfl⟩)

theorem IsShiftedFiltrationSup.translateLevels (h : b.IsShiftedFiltrationSup y n) (c : ℝ) : b.IsShiftedFiltrationSup (y.translateLevels c) (T.approx_tensor_pow (-c) n) := by
  have hc := b.local_subspace_mem_closed
  have e β : T.approx_tensor_pow (-β) (b.localSubspaceOrderHom ((y.translateLevels c).step β)) = T.approx_tensor_pow (-c) (T.approx_tensor_pow (-(β - c)) (b.localSubspaceOrderHom (y.step (β - c)))) := by
    rw [step_translate_levels, ← shift_add_closed _ _ (hc _)]; congr 1; ring
  have hB {B} (hB : B ∈ T.C Unit) := T.shift_mem_closed c B hB
  refine ⟨T.shift_mem_closed _ n h.1, ?_, fun B hB' ub ↦ ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact (e β).trans_le ((shift_le_shift_iff_closed _ (T.shift_mem_closed _ _ (hc _)) h.1).2 (h.2.1 _ ⟨_, rfl⟩))
  · have e' : T.approx_tensor_pow (-c) (T.approx_tensor_pow c B) = B := by rw [← shift_add_closed _ _ hB', neg_add_cancel, shift_zero_closed hB']
    rw [← e', shift_le_shift_iff_closed _ h.1 (hB hB')]
    refine h.2.2 _ (hB hB') ?_
    rintro _ ⟨β, rfl⟩
    have := ub _ ⟨β + c, rfl⟩
    simp only [e, add_sub_cancel_right] at this
    rw [← e'] at this
    exact (shift_le_shift_iff_closed (-c) (T.shift_mem_closed _ _ (hc _)) (hB hB')).1 this

variable (hm : M.totalValuation = 1)
include hm

variable (b) in
/-- Every filtration admits a local supremum lattice in L whose degree equals its mean. -/
theorem exists_local_lub_and_degree_eq_mean (y : M.F) : ∃ n ∈ T.L Unit, b.IsShiftedFiltrationSup y n ∧ T.integerMatrixDegreeDefect n = y.slopeMoment := by
  have f : (fun β ↦ T.endomorphismRank (b.localSubspaceOrderHom (y.step β)) - if β < 0 then (card Unit : ℝ) else 0) =
      fun β ↦ val (y.step β) - if β < 0 then Shukta.totalValuation (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← lattice_val_eq_subspace_rank, total_valuation_eq_total_mass, hm, card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, e⟩ := exists_lattice_closedSup_integral (fun β ↦ (b.pure (y.step β)).1)
    (fun β β' h ↦ b.localSubspaceOrderHom.mono (y.anti h)) (by rw [f]; exact y.integrable_val_step_sub_strict_baseline)
  exact ⟨n, hn, hj, by rw [e, f, ← slope_moment_eq_integral_strict_center]⟩

theorem IsShiftedFiltrationSup.stepBoxUnion_mem_sublattice (h : b.IsShiftedFiltrationSup y n) : n ∈ T.L Unit ∧ T.integerMatrixDegreeDefect n = y.slopeMoment := by
  obtain ⟨n', hn', h', e⟩ := exists_local_lub_and_degree_eq_mean b hm y
  rw [le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)]; exact ⟨hn', e⟩

theorem IsShiftedFiltrationSup.degree_inf_o_eq_inf_zero_mean (h : b.IsShiftedFiltrationSup y n) : T.integerMatrixDegreeDefect (n ⊓ T.o) = (y ⊓ 0).slopeMoment := by
  have ho : T.o ∈ T.C Unit := AdelicEntropyBound.base_pow_mem_closed
  have term β : T.approx_tensor_pow (-β) (b.localSubspaceOrderHom ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.approx_tensor_pow (-β) T.o else T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β)) := by
    rw [step_sup_filtrations, zero_filtration_step]; split_ifs <;> simp [b.local_subspace_map_top hm, ClosedSubspaceSystem.subspace_pow_unit_eq]
  have hz : b.IsShiftedFiltrationSup (y ⊔ 0) (n ⊔ T.o) := by
    refine ⟨(T.C Unit).sup_mem h.1 ho, ?_, fun B hB ub ↦ sup_le (h.2.2 B hB ?_) ?_⟩
    · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
      exacts [(T.shift_le_self_of_nonneg _ (by linarith) _ ho).trans le_sup_right, (h.2.1 _ ⟨β, rfl⟩).trans le_sup_left]
    · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
      exacts [((shift_le_shift_iff_closed _ (b.local_subspace_mem_closed _) ho).2 (b.local_subspace_le_base _)).trans this, this]
    · simpa [shift_zero_closed ho] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)
  have e := defect_sup_add_inf (h.stepBoxUnion_mem_sublattice hm).1 origin_mem_unit_lattice
  have := filtration_mean_modular y 0
  rw [(hz.stepBoxUnion_mem_sublattice hm).2, (h.stepBoxUnion_mem_sublattice hm).2, defect_base_pow_eq_zero] at e; rw [slope_moment_zero] at this; linarith

theorem IsShiftedFiltrationSup.meet_closed (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n') (e : (y ⊔ y').slopeMoment ≤ T.integerMatrixDegreeDefect (n ⊔ n')) :
    b.IsShiftedFiltrationSup (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, hm', hj, e'⟩ := exists_local_lub_and_degree_eq_mean b hm (y ⊓ y')
  obtain ⟨l, d⟩ := h.stepBoxUnion_mem_sublattice hm
  obtain ⟨l', d'⟩ := h'.stepBoxUnion_mem_sublattice hm
  have mod := defect_sup_add_inf l l'
  have := filtration_mean_modular y y'
  rw [d, d'] at mod
  rwa [← eq_of_le_of_defect_le_closed hm' ((T.L Unit).inf_mem l l')
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [e']; linarith)]

theorem IsShiftedFiltrationSup.loc_step_zero_sup_le_inf_o_sup (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n')
    (e : (y ⊔ y').slopeMoment ≤ T.integerMatrixDegreeDefect (n ⊔ n')) : b.localSubspaceOrderHom (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := exists_local_lub_and_degree_eq_mean b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx origin_mem_unit_lattice
  have l := ho (h.stepBoxUnion_mem_sublattice hm).1
  have l' := ho (h'.stepBoxUnion_mem_sublattice hm).1
  have m1 := defect_sup_add_inf l l'
  rw [inf_inf_inf_comm, inf_idem, (h.meet_closed hm h' e).degree_inf_o_eq_inf_zero_mean hm, h.degree_inf_o_eq_inf_zero_mean hm, h'.degree_inf_o_eq_inf_zero_mean hm] at m1
  have := filtration_mean_modular (y ⊓ 0) (y' ⊓ 0)
  rw [← filtration_sup_inf_zero_distrib, inf_inf_inf_comm, inf_idem] at this
  rw [eq_of_le_of_defect_le_closed ((T.L Unit).sup_mem l l') (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.degree_inf_o_eq_inf_zero_mean hm]; linarith), ← step_sup_filtrations]
  exact le_inf (by simpa [shift_zero_closed (b.local_subspace_mem_closed _)] using hj.2.1 _ ⟨0, rfl⟩) (b.local_subspace_le_base _)
end SaturatedSubspaceEmbedding
namespace ShuktaConstructionData

private theorem global_pairInput_eq_sup_shift_mean (Z : ShuktaConstructionData) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (β β' : ℝ) :
    Z.J (pairInput x β x' β') = ((Z.F x).translateLevels β ⊔ (Z.F x').translateLevels β').slopeMoment := by
  have statusFlagWeight : HasStdBasisCols (pairInput x β x' β').v := fun _ ↦ ⟨false, fun _ ↦ by simp [pairInput]⟩
  rw [← Z.rep.deg _ (pairInput_valid hx hx' β β'), integralDegreeFunctional_eq_degree, matrixFiltrationDegree_eq_shifted_zero Z.rep.mass statusFlagWeight,
    matrixFiltrationDegree_eq_mean Z.rep.mass statusFlagWeight]
  congr 1 with b
  simp [matrixFiltrationObj_step, matrixSpanSubspace, iSup_bool_eq, pairInput, boxDefect_unit_one_eq_self, sup_comm]

namespace PrimeLocalData
variable {Z : ShuktaConstructionData} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)
include hℓ

private theorem unitSubspace_is_local_lub {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) : D.localizationMorphism.IsShiftedFiltrationSup (Z.F x) (D.R.U x) := by
  simpa only [SaturatedSubspaceEmbedding.IsShiftedFiltrationSup, D.loc_step_eq_limit x _ hx] using
    D.R.unitSubspace_is_sup_shifted_limitStep isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hx

private theorem eval_sup_shift_eq {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (β β' : ℝ) :
    D.R.T.integerMatrixDegreeDefect (D.R.T.approx_tensor_pow (-β) (D.R.U x) ⊔ D.R.T.approx_tensor_pow (-β') (D.R.U x')) =
      ((Z.F x).translateLevels β ⊔ (Z.F x').translateLevels β').slopeMoment := by
  rw [← global_pairInput_eq_sup_shift_mean Z hx hx', Z.model.densitySubgraph.degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hx hx', ← Z.pair_val_eq_shift_add_excess_integral hℓ D.R hx hx',
    ← (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hx hx', ← D.R.value _ (pairInput_valid hx hx' β β'),
    matrixSup_bool_eq_sup]
  simp [pairInput, boxDefect_unit_one_eq_self]

private theorem loc_step_sup_le_approxStep_sup {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (b b' t : ℝ) :
    D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.approxStep x b t ⊔ D.R.approxStep x' b' t := by
  obtain ⟨ξ, hXiValueCondition⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = exp t := ⟨⟨_, (exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hXiValueCondition]
    positivity
  have step_eq {z : IndexedPartitionFiltration RichIndex} (hz : z.HasFiniteFiltrationSupport) c :
      (Z.F (z.scaleFiltration (exp t))).step (exp t * c) = (Z.F z).step c := by
    rw [← hXiValueCondition, Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model hz hξ, smul_filtration_step hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := isAdmissibleClass_finiteSupport.scale hx (exp_pos t)
  have hX' := isAdmissibleClass_finiteSupport.scale hx' (exp_pos t)
  have h := ((unitSubspace_is_local_lub hℓ D hX).translateLevels (-(exp t * b))).loc_step_zero_sup_le_inf_o_sup Z.rep.mass
    ((unitSubspace_is_local_lub hℓ D hX').translateLevels (-(exp t * b'))) (eval_sup_shift_eq hℓ D hX hX' _ _).ge
  simp only [step_translate_levels, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

/-- The prime localization morphism preserves binary joins of filtration steps exactly. -/
theorem loc_step_sup_exact {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (b b' : ℝ) :
    D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b) ⊔ D.localizationMorphism.localSubspaceOrderHom ((Z.F x').step b') := by
  have H {z : IndexedPartitionFiltration RichIndex} (hz : z.HasFiniteFiltrationSupport) c φ :=
    (ClosedSubspaceSystem.closedInf_spec_antitone_curve (fun t ↦ (D.R.T.C Unit).inf_mem AdelicEntropyBound.base_pow_mem_closed
      (D.R.T.shift_mem_closed _ _ (D.R.mem _ (isAdmissibleClass_finiteSupport.scale hz (exp_pos t)))))
    (D.R.approxStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand
    (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hz c)).2 φ
  refine le_antisymm (ClosedSubspaceSystem.le_of_forall_le_nat_truncate (D.localizationMorphism.pure _).1.1 ((D.R.T.C Unit).sup_mem (D.localizationMorphism.pure _).1.1 (D.localizationMorphism.pure _).1.1) fun φ ↦ ?_) (D.localizationMorphism.localSubspaceOrderHom.monotone.le_map_sup _ _)
  rw [D.loc_step_eq_limit x b hx, D.loc_step_eq_limit x' b' hx']
  exact CompleteRelativeRankSystem.closed_superlevel_of_degree_usc D.R.T.toCompleteRelativeRankSystem (l := atTop)
      ((RelativeRankSubspaceSystem.IsReductionCompatible.join_closed (H hx b φ) (H hx' b' φ)).mono
    (.of_forall (loc_step_sup_le_approxStep_sup hℓ D hx hx' b b'))
    (.of_forall fun _ ↦ (sup_sup_distrib_right _ _ _).ge))

/-- Prime-local ranks of integer matrix combinations of limiting steps are power invariant. -/
theorem prime_local_rank_power_invariant {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    D.R.T.endomorphismRank (SubspaceSystem.Sub.matrixSupSubspace v fun i => D.R.upperRayWithBot (c.pow (x i)) (a i)) =
      D.R.T.endomorphismRank (SubspaceSystem.Sub.matrixSupSubspace v fun i => D.R.upperRayWithBot (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i))) (a i)) := by
  let x₀ := fun o : Option κ ↦ o.elim inducedConstruction fun i ↦ listAddFiltration (List.ofFn (x i))
  let x₁ := fun o : Option κ ↦ o.elim inducedConstruction fun i ↦ c.pow (x i)
  have key := D.R.local_shift_homog_of_val_homog isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand
    (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) x₀ x₁ (fun o ↦ o.rec isAdmissibleClass_finiteSupport.zero fun i ↦ (c.hasFiniteSupport_replication_pow (h i)).2)
    (fun o ↦ o.rec isAdmissibleClass_finiteSupport.zero fun i ↦ (c.hasFiniteSupport_replication_pow (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y := fun i j ↦ ((a' i).elim inducedConstruction fun k ↦ x k j).scaleFiltration (ξ i)
  have hy i j : (y i j).IsSupportedFiltration (c.I j) := by
    refine .scaleFiltration ?_ (hξ i)
    cases a' i
    exacts [isSupported_zeroFiltration, h _ j]
  have e i : (x₁ (a' i)).scaleFiltration (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).scaleFiltration (ξ i) = listAddFiltration (List.ofFn (y i)) := by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, zeroFiltration_scale_eq (hξ i), c.replication_pow_zero, c.replication_pow_scale_comm (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.power_inv_prime_delta ℓ hℓ c v' y β hv' hy
end PrimeLocalData
end ShuktaConstructionData
structure ShuktaReductionData (A : FilteredSubspaceSystem ℚ) {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding A.M T) (K : Type) [Field K] where
  res : FilteredSubspaceSystem K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  reduction_preserves_rank : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), RankedSubspaceSystem.subspaceRank (M := res.M) (red S) = RankedSubspaceSystem.subspaceRank S
  reduction_realization_step : ∀ (x : IndexedPartitionFiltration RichIndex) a, x.HasFiniteFiltrationSupport → red ((A.F x).step a) = (res.F x).step a
  reduction_equivariant : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  reduction_preserves_direct_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.degree_direct_sum_of_generated S' : A.M.Sub (ι ⊕ κ)) = (red S).degree_direct_sum_of_generated (red S')
  reduction_map_le_and_defect_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (castIntMatrix _ t) ≤ red (S.map (castIntMatrix ℚ t)) ∧
    res.M.rel (red (S.map (castIntMatrix ℚ t))) ((red S).map (castIntMatrix _ t)) ≤
      T.rel (b.localSubspaceOrderHom (S.map (castIntMatrix ℚ t))) ((b.localSubspaceOrderHom S).map t)
namespace ValuedFiltration
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

/-- Predicate that an order hom preserves all pairwise step-intersection ranks between two filtrations. -/
def PreservesPairInfRank (x y : ValuedFiltration L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem PreservesPairInfRank.dist_eq_scaled_dist {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) :
    dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y := by
  have e : jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y :=
    joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ by
      rw [joint_slope_real_Ici_prod_Ici]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_eq_slope_difference_moment, dist_sq_eq_slope_difference_moment, e])

theorem PreservesPairInfRank.map_box_of_pairing_eq {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_dist_eq f statusFlagWeight ht (h.dist_eq_scaled_dist statusFlagWeight ht)

include statusFlagWeight ht in
theorem PreservesPairInfRank.flat_locus_smul_directions {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) (t : ℝ≥0) : PreservesPairInfRank f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [smul_eq_act_on_filtration, step_scale_filtration, ↓reduceIte, step_const_cut]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, statusFlagWeight]
    · rw [map_bot_of_val_preserving f statusFlagWeight, bot_inf_eq, bot_inf_eq, NormalizedCompleteValuedLattice.val_bot, NormalizedCompleteValuedLattice.val_bot]
  · rw [smul_filtration_step t0]
    exact h _ b
end ValuedFiltration

namespace FilteredSubspaceSystem
variable {K K' : Type} [Field K] [Field K'] (A : FilteredSubspaceSystem K)

/-- Structure certifying that an equivariant rank-preserving order hom transports a FilteredSubspaceSystem across fields. -/
structure FilteredReductionHom (N : RankedSubspaceSystem.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) N) : Prop where
  subspaceRank : ∀ S, RankedSubspaceSystem.subspaceRank (f S) = RankedSubspaceSystem.subspaceRank S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport → ValuedFiltration.PreservesPairInfRank f (A.F x) (A.F x')
  power : ∀ {m} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ), (∀ i j, (x i j).IsSupportedFiltration (c.I j)) →
    RankedSubspaceSystem.subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      RankedSubspaceSystem.subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => v r i)
        (f ((A.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))))

variable {A} {N : RankedSubspaceSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : SubspaceSystemAction (finiteRenamingGroup RichIndex) N} (h : A.FilteredReductionHom N f b)

def FilteredReductionHom.shukta_witness_of_extremal_flat : FilteredSubspaceSystem K' where
  M := N
  mass := by
    show RankedSubspaceSystem.subspaceRank (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.subspaceRank]
    exact A.mass
  F x := ValuedFiltration.mapValuationPreserving f h.subspaceRank h.top (A.F x)
  act := b.toSubspaceSystemAction
  subspace_action_preserves_rank := b.subspaceRank
  realization_step_equivariant g x a hx := (h.act g _).trans (congrArg f (A.realization_step_equivariant g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, ValuedFiltration.map_valuation_preserving_smul]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).map_box_of_pairing_eq h.subspaceRank h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩ ⟨I, hx⟩).flat_locus_smul_directions h.subspaceRank h.top ϱ
    rw [A.lift ϱ I x hx, k.map_box_of_pairing_eq h.subspaceRank h.top, ValuedFiltration.map_valuation_preserving_smul]
  common_lift_preserves_distance ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).dist_eq_scaled_dist h.subspaceRank h.top).trans
      ((A.common_lift_preserves_distance ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_eq_scaled_dist h.subspaceRank h.top).symm)
  power := h.power

end FilteredSubspaceSystem
end Shukta
end
end
end
