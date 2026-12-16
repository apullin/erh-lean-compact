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

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Shukta.LocalRankComparison
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false

section SupportedFiltrationPair
variable {N : Type} [AlphabetFamily N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N} {x x' : IndexedPartitionFiltration N}

theorem pair_input_valid (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (FiltrationMatrixInput.commonRefinement x x' ϑ).IsAdmissibleInput Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem pair_val_flip_shift (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + f (FiltrationMatrixInput.commonRefinement x' x (-ϑ)) := by
  have r := h.raise (FiltrationMatrixInput.commonRefinement x' x (-ϑ)) ϑ (pair_input_valid hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := pair_input_valid hx' hx (-ϑ)
  have v' := pair_input_valid hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [FiltrationMatrixInput.commonRefinement, FiltrationMatrixInput.withShifts]
    | intro i j; cases i <;> cases j <;> simp [FiltrationMatrixInput.commonRefinement, FiltrationMatrixInput.withShifts]
variable (f x x') in
def scaledMidpointDistance (ϑ : ℝ) : ℝ := (f (FiltrationMatrixInput.commonRefinement x x' ϑ) - ϑ) + (f (FiltrationMatrixInput.commonRefinement x' x ϑ) - ϑ)

private theorem pair_input_map_eq (φ : IndexedPartitionFiltration N → IndexedPartitionFiltration N) (ϑ : ℝ) :
    (FiltrationMatrixInput.commonRefinement x x' ϑ).mapFiltrations φ = FiltrationMatrixInput.commonRefinement (φ x) (φ x') ϑ := by
  unfold FiltrationMatrixInput.mapFiltrations FiltrationMatrixInput.commonRefinement
  congr 1
  funext b
  cases b <;> rfl

theorem symPairExcess_comm : scaledMidpointDistance f x x' = scaledMidpointDistance f x' x :=
  funext fun _ => add_comm _ _
theorem symPairExcess_move_invariant (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (ConfigSpace N)}
    (hg : IsFiniteRenaming g) : scaledMidpointDistance f (x.move g) (x'.move g) = scaledMidpointDistance f x x' := by
  funext ϑ
  simp only [scaledMidpointDistance, ← h.move _ g (pair_input_valid hx hx' ϑ) hg, ← h.move _ g (pair_input_valid hx' hx ϑ) hg,
    pair_input_map_eq]
theorem symPairExcess_add_disjoint_eq (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.IsSupportedFiltration I)
    (hI' : x'.IsSupportedFiltration I) {w : IndexedPartitionFiltration N} (hw : Q w) (hw' : w.IsSupportedFiltration I') (hd : Disjoint I I') :
    scaledMidpointDistance f (x.add w) (x'.add w) = scaledMidpointDistance f x x' := by
  funext ϑ
  simp only [scaledMidpointDistance, ← h.context _ I I' w (pair_input_valid hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (pair_input_valid hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    pair_input_map_eq]
variable [DecidableEq N]

theorem shift_loss_eq_integral_excess (R : LocalSubspaceRealization Q f) (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift n n' ϑ = f (FiltrationMatrixInput.commonRefinement x x' ϑ) - ϑ := by
  have p : R.T.approx_tensor_pow (-ϑ) (R.U x') = (ShiftedValuedLattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.shift_eq_lattice_shift_neg, neg_neg]
    try rfl
  rw [← R.toReal_rel_shift_eq hx hx' h, ← hn, p, ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel,
    ENNReal.toReal_ofReal (ContinuousValuedLattice.rel_nonneg _ _)]
  rfl
theorem symPairExcess_eq_place_shift_sum (R : LocalSubspaceRealization Q f) (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    scaledMidpointDistance f x x' = fun ϑ => ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift n n' ϑ + ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift n' n ϑ := by
  funext ϑ
  simp only [scaledMidpointDistance, shift_loss_eq_integral_excess R h hx hx' hn hn', shift_loss_eq_integral_excess R h hx' hx hn' hn]
end SupportedFiltrationPair

section GaussianInterpolationData
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G : ShiftedLatticeFiltration L)
theorem shift_loss_nonneg (r : ℝ) : 0 ≤ ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r := ContinuousValuedLattice.rel_nonneg _ _
theorem antitone_shift_loss : Antitone (ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G) :=
  fun _ _ hr => ContinuousValuedLattice.rel_le_rel_of_right_ge _ (G.monotone_filtration_shift_orbit hr)
theorem place_dist_sq_eq_two_integral_shift :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r + ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift G F r) := by
  rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (shift_loss_nonneg F G r) (shift_loss_nonneg G F r)))]
end GaussianInterpolationData

section Cube
variable {q : ℕ} {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex}

variable (x) in
def modularBasisCoordinates (A : Finset (Fin q)) (s : Fin q → Bool) : IndexedPartitionFiltration RichIndex :=
  IndexedPartitionFiltration.joinVal A fun i => (x (s i)).embedCopyFiltration i

variable (I) in
def finMulArrowEquiv (A : Finset (Fin q)) : Finset RichIndex := A.biUnion fun i => I.image (RichIndex.pairCopyEmbed i)

private theorem disjoint_copy_image_fin {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (RichIndex.pairCopyEmbed i)) (I.image (RichIndex.pairCopyEmbed j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (RichIndex.pairCopyEmbed_injective e).1.symm)
theorem disjoint_copy_image_cube_supp {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (RichIndex.pairCopyEmbed i)) (finMulArrowEquiv I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => disjoint_copy_image_fin (j := j) fun e => h (e ▸ hj)
theorem cubeInput_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    modularBasisCoordinates x (insert i A) s = ((x (s i)).embedCopyFiltration i).add (modularBasisCoordinates x A s) :=
  IndexedPartitionFiltration.joinVal_insert_eq_add A i _
theorem cubeInput_update_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    modularBasisCoordinates x A (Function.update s i b) = modularBasisCoordinates x A s := by
  unfold modularBasisCoordinates IndexedPartitionFiltration.joinVal
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).embedCopyFiltration j t = (x (s j)).embedCopyFiltration j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).IsSupportedFiltration I)
include hx

theorem cubeInput_supp (A : Finset (Fin q)) (s : Fin q → Bool) : (modularBasisCoordinates x A s).IsSupportedFiltration (finMulArrowEquiv I A) :=
  IndexedPartitionFiltration.isSupported_joinVal_disjoint A _ _ (fun i _ => (hx _).embedCopyFiltration i) fun _ _ _ _ => disjoint_copy_image_fin
variable {f : FiltrationFunctional RichIndex} (h : UniformDegreeEstimates IndexedPartitionFiltration.HasFiniteFiltrationSupport f)
include h

theorem symPairExcess_copy_flip (c : ℕ) (b : Bool) :
    scaledMidpointDistance f ((x b).embedCopyFiltration c) ((x !b).embedCopyFiltration c) = scaledMidpointDistance f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
  rw [hg _ (hx b), hg _ (hx !b), symPairExcess_move_invariant h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [symPairExcess_comm, rfl]
theorem symPairExcess_cube_edge_eq (s : Fin q → Bool) (i : Fin q) :
    scaledMidpointDistance f (modularBasisCoordinates x Finset.univ s) (modularBasisCoordinates x Finset.univ (Function.update s i !s i)) =
      scaledMidpointDistance f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), cubeInput_insert, cubeInput_insert, Function.update_self,
    cubeInput_update_not_mem hi, symPairExcess_add_disjoint_eq h ⟨_, (hx _).embedCopyFiltration i⟩ ⟨_, (hx _).embedCopyFiltration i⟩ ((hx _).embedCopyFiltration i)
      ((hx _).embedCopyFiltration i) ⟨_, cubeInput_supp hx _ s⟩ (cubeInput_supp hx _ s) (disjoint_copy_image_cube_supp hi)]
  exact symPairExcess_copy_flip hx h i (s i)
end Cube

section Zero
variable (Z : ShuktaConstructionData) {x x' : IndexedPartitionFiltration RichIndex}

theorem global_pair_val_eq_shift_add_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) :
    Z.J (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : ValuedFiltration.jointSlopeMeasure (Z.F x) (Z.F x') = bivariateGaussianLaw p q r :=
    ValuedFiltration.measure_eq_of_real_Ici_prod_Ici fun a b => by rw [ValuedFiltration.joint_slope_real_Ici_prod_Ici, bivariateGaussianLaw_quadrant_eq, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [ValuedFiltration.dist_sq_eq_slope_difference_moment, law, integral_sub_sq_bivariateGaussian]
  rw [Z.rep.pair_val_eq_shift_add_excess_integral isAdmissibleClass_finiteSupport Z.model hx hx' ϑ, law, integral_excess_bivariateGaussian hd]
theorem symPairExcess_global_eq_two_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    scaledMidpointDistance Z.J x x' = fun ϑ => 2 * gaussianExcessIntegral (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [scaledMidpointDistance, global_pair_val_eq_shift_add_excess Z hx hx', global_pair_val_eq_shift_add_excess Z hx' hx, dist_comm]
  ring
theorem lift_limit_dist_sq_add_disjoint {I I' : Finset RichIndex} {y y' : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I)
    (hy : y.IsSupportedFiltration I') (hy' : y'.IsSupportedFiltration I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact RankedSubspaceSystem.Indep.dist_sq_convolve_eq_add_of_indep (Z.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _) (SubspaceSystem.isClosedFamily_generatedSubspaces _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model ⟨I, hx⟩).1.trans
      (Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model ⟨I, hx'⟩).1.symm)
theorem global_dist_sq_eq_two_integral_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) : IntegrableOn (scaledMidpointDistance Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, scaledMidpointDistance Z.J x x' ϑ :=
  Z.rep.dist_sq_eq_norm_sq_sub_pairing isAdmissibleClass_finiteSupport Z.model hx hx'
theorem cubeInput_antipodal_dist_sq {q : ℕ} {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex} (hx : ∀ b, (x b).IsSupportedFiltration I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (modularBasisCoordinates x A s)) (Z.F (modularBasisCoordinates x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [modularBasisCoordinates, IndexedPartitionFiltration.joinVal_empty_eq_zero]
  | insert i A hi ih =>
    simp only [cubeInput_insert]
    rw [lift_limit_dist_sq_add_disjoint Z ((hx (s i)).embedCopyFiltration i) ((hx !s i).embedCopyFiltration i) (cubeInput_supp hx A s)
      (cubeInput_supp hx A _) (disjoint_copy_image_cube_supp hi), ih,
      (global_dist_sq_eq_two_integral_excess Z ⟨_, (hx (s i)).embedCopyFiltration i⟩ ⟨_, (hx !s i).embedCopyFiltration i⟩).2,
      symPairExcess_copy_flip hx Z.model.degree_bounds_at_two_thousand i (s i), ← (global_dist_sq_eq_two_integral_excess Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : ShuktaConstructionData) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : IndexedPartitionFiltration RichIndex}
include hℓ

theorem log_prime_mul_val_sub_prime_le {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput RichIndex ρ κ}
    (hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) {C : ℝ} (hC : ∀ sh w, IsTransportWeight s.v sh w → weightedLogEntropy s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectBounds.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem symPairExcess_global_sub_two_le_prime (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) :
    scaledMidpointDistance Z.J x x' ϑ - 2 ≤ scaledMidpointDistance (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : IndexedPartitionFiltration RichIndex) (hy : y.HasFiniteFiltrationSupport) (hy' : y'.HasFiniteFiltrationSupport) =>
    log_prime_mul_val_sub_prime_le Z hℓ (pair_input_valid hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have partitionEntropy := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at partitionEntropy
      simpa [weightedLogEntropy, FiltrationMatrixInput.commonRefinement, Fintype.sum_bool, Finset.univ_unique] using partitionEntropy
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have hLogPrimePos : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [scaledMidpointDistance]
  nlinarith
variable (R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ))
include R

/-- Embeds finitely supported inputs into the prime place with squared distances given by symmetric excess integrals. -/
theorem exists_prime_place_embedding : ∃ n : {x : IndexedPartitionFiltration RichIndex // x.HasFiniteFiltrationSupport} → R.T.X, ∀ x x',
    IntegrableOn (scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt hPointwiseRewrite using fun y : {x : IndexedPartitionFiltration RichIndex // x.HasFiniteFiltrationSupport} =>
    R.exists_filtered_elem isAdmissibleClass_finiteSupport Z.model (Z.model.isDominatedLocalValuation_prime hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [symPairExcess_eq_place_shift_sum R (Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ) y.2 y'.2 (hPointwiseRewrite y).1 (hPointwiseRewrite y').1]
  exact ⟨(ShiftedLatticeFiltration.integrableOn_shift_loss_pos _ _).add (ShiftedLatticeFiltration.integrableOn_shift_loss_pos _ _),
    (antitone_shift_loss _ _).add (antitone_shift_loss _ _), fun _ => add_nonneg (shift_loss_nonneg _ _ _)
      (shift_loss_nonneg _ _ _), place_dist_sq_eq_two_integral_shift _ _⟩
/-- Hypercube CAT(0) comparison shows the prime excess integral dominates the global excess integral. -/
theorem integral_global_excess_le_prime {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex} (hx : ∀ b, (x b).IsSupportedFiltration I) :
    ∫ ϑ in Ioi 0, scaledMidpointDistance Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, scaledMidpointDistance (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨placeEmbed, hPlaceEmbedSpec⟩ := exists_prime_place_embedding Z hℓ R
  have plus : ∀ b, (x b).HasFiniteFiltrationSupport := fun b => ⟨I, hx b⟩
  have cont : Continuous (scaledMidpointDistance Z.J (x true) (x false)) := by
    rw [symPairExcess_global_eq_two_excess Z (plus true) (plus false)]
    exact continuous_const.mul (continuous_gaussian_excess _)
  refine integral_Ioi_le_of_scaled_bound (global_dist_sq_eq_two_integral_excess Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have hDimPosReal : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (modularBasisCoordinates x Finset.univ s).HasFiniteFiltrationSupport :=
    fun s => ⟨_, cubeInput_supp hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, scaledMidpointDistance Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (placeEmbed ⟨_, pc s⟩) (placeEmbed ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := hPlaceEmbedSpec ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have hCubeAntipodalDist : dist (Z.F (modularBasisCoordinates x Finset.univ s)) (Z.F (modularBasisCoordinates x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg hDimPosReal.le dist_nonneg)).1 (by
        rw [cubeInput_antipodal_dist_sq Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := scaled_intervalIntegral_sub_le_Ioi cont int nn hDimPosReal hξ fun t => by
      have g := symPairExcess_global_sub_two_le_prime Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [symPairExcess_global_eq_two_excess Z (pc _) (pc _), hCubeAntipodalDist, gaussian_excess_scale_homog hDimPosReal.le] at g
      simp only [symPairExcess_global_eq_two_excess Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((CompleteCAT0Space.sum_cube_antipodal_dist_sq_le_edges _ fun s => placeEmbed ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(hPlaceEmbedSpec ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, symPairExcess_cube_edge_eq hx (Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ)]))
  simp at key
  nlinarith
/-- On nonnegative shifts, every prime valuation Δ ℓ agrees with the global valuation J on pairs. -/
theorem prime_delta_pair_eq_global_of_nonneg (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) {ϑ : ℝ} (hStepNonneg : 0 ≤ ϑ) :
    Z.Δ ℓ (FiltrationMatrixInput.commonRefinement x x' ϑ) = Z.J (FiltrationMatrixInput.commonRefinement x x' ϑ) := by
  obtain ⟨I, hI⟩ := IndexedPartitionFiltration.tight_of_eventual_support_bound (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨placeEmbed, hPlaceEmbedSpec⟩ := exists_prime_place_embedding Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.primeDefectBounds.le ℓ hℓ _ (pair_input_valid hx hx' t))
    (Z.model.primeDefectBounds.le ℓ hℓ _ (pair_input_valid hx' hx t))
  have e := eq_of_le_and_integral_ge_Ioi (hPlaceEmbedSpec ⟨x, hx⟩ ⟨x', hx'⟩).1 (global_dist_sq_eq_two_integral_excess Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_global_excess_le_prime Z hℓ R hI) (hPlaceEmbedSpec ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [symPairExcess_global_eq_two_excess Z hx hx']
      exact continuous_const.mul (continuous_gaussian_excess _)) hStepNonneg
  have := le ϑ
  simp only [scaledMidpointDistance] at e
  linarith [this.1, this.2]
end Prime

end Shukta.LocalRankComparison
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Shukta.LocalRankComparison

variable (Z : ShuktaConstructionData) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)) (hp : HasGaussianPairFormula IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem limitStep_pure_and_rank_eq_tail {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (β : ℝ) : R.T.IsSaturatedSubspace (R.upperRayWithBot x β) :=
  (R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hp hx β).1

theorem int_comb_limitStep_mem_C_and_le (v : Matrix ρ κ ℤ) {x : κ → IndexedPartitionFiltration RichIndex} (hx : ∀ i, (x i).HasFiniteFiltrationSupport) (b : κ → ℝ) :
    SubspaceSystem.Sub.matrixSupSubspace v (fun i => R.upperRayWithBot (x i) (b i)) ∈ R.T.C ρ ∧
      SubspaceSystem.Sub.matrixSupSubspace v (fun i => R.upperRayWithBot (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => limitStep_pure_and_rank_eq_tail Z hℓ R hp (hx i) (b i)
  refine ⟨?_, matrix_sup_le_pow_of_forall_le v fun i => by simpa only [SubspaceSystem.Sub.subspace_pow_unit_eq] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.map_mem_closed _ _ (hr i).1

theorem integral_sat_rank_eq_global_val [DecidableEq ρ] {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) :
    ∫ b, (R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.isDominatedLocalValuation_prime hℓ
  have hB := R.scaled_val_sandwich_integrals isAdmissibleClass_finiteSupport hΔ.degree_bounds_at_two_thousand hp s hs
  have hCardinalityPos : ∀ ξ, 0 < ξ → (s.scaleFiltration ξ).IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport := fun ξ hξ =>
    ⟨fun i => isAdmissibleClass_finiteSupport.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => int_comb_limitStep_mem_C_and_le Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (monotoneOn_local_shift_div (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((ClosedSubspaceSystem.saturateSubspace_spec (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      le_of_mul_sub_const_le_mul fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (hCardinalityPos ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := exists_upper_bound_weightedLogEntropy s.v
    refine le_of_mul_sub_const_le_mul (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := log_prime_mul_val_sub_prime_le Z hℓ (hCardinalityPos ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → IndexedPartitionFiltration RichIndex} (hx : ∀ i, (x i).HasFiniteFiltrationSupport) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
/-- Local saturation rank of an integer matrix combination of limiting step subspaces shifted by t. -/
def localLevelRank (t : ℝ) : ℝ := R.T.endomorphismRank (R.T.saturateSubspace (SubspaceSystem.Sub.matrixSupSubspace v fun i => R.upperRayWithBot (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def matrixFiltrationRank (t : ℝ) : ℝ := RankedSubspaceSystem.subspaceRank (M := Z.M) (SubspaceSystem.Sub.matrixSupSubspace (castIntMatrix ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem localLevelRank_antitone : Antitone (localLevelRank Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => int_comb_limitStep_mem_C_and_le Z hℓ R hp v hx fun i => t + b i
  exact sat_rank_mono_of_le (m t').1 (m t).1 (m t).2 (monomial_span_mono v fun i =>
    R.limitStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hp (hx i) (by linarith))

omit hℓ hp hx in
theorem matrixFiltrationRank_antitone : Antitone (matrixFiltrationRank Z v x b) := fun t t' h =>
  RankedSubspaceSystem.subspace_rank_mono (monomial_span_mono _ fun i => (Z.F (x i)).anti (by linarith))

theorem localLevelRank_left_diff_le_sum {ε : ℝ} (hε : 0 < ε) : localLevelRank Z R v x b (-ε) - localLevelRank Z R v x b 0 ≤
    ∑ i, (gaussianTailProb (x i).norm (b i - ε) - gaussianTailProb (x i).norm (b i)) := by
  have hr := fun i t => R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hp (hx i) t
  refine (sat_rank_int_comb_diff_le_sum v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.limitStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem globalLevelRank_left_diff_le_sum {ε : ℝ} (hε : 0 < ε) : matrixFiltrationRank Z v x b (-ε) - matrixFiltrationRank Z v x b 0 ≤
    ∑ i, (gaussianTailProb (x i).norm (b i - ε) - gaussianTailProb (x i).norm (b i)) := by
  refine (ranked_int_comb_diff_le_sum (M := Z.M) (castIntMatrix ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.realization_step_rank_eq_gaussian isAdmissibleClass_finiteSupport Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def restrictToDigitInterval (δ : ℝ) : FiltrationMatrixInput RichIndex ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => IndexedPartitionFiltration.inducedConstruction, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem cutInput_valid (δ : ℝ) : (restrictToDigitInterval v x b δ).IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport :=
  ⟨fun | .inl i => hx i | .inr _ => isAdmissibleClass_finiteSupport.zero,
    fun j => ⟨.inr j, fun j' => by simp [restrictToDigitInterval, Matrix.one_apply]⟩⟩

theorem sat_rank_cutInput_eq_ite (δ t : ℝ) : R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace (restrictToDigitInterval v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else localLevelRank Z R v x b t := by
  simp only [LocalSubspaceRealization.levelSubspace, restrictToDigitInterval]
  rw [int_comb_fromCols_one_eq_sup_pow (V := R.upperRayWithBot IndexedPartitionFiltration.inducedConstruction (t - δ)) v fun _ => rfl,
    R.limitStep_zero_eq_ite isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (int_comb_limitStep_mem_C_and_le Z hℓ R hp v hx _).2, sat_rank_o_pow_eq_card]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem global_integrand_cutInput_eq_ite (δ t : ℝ) : matrixFiltrationIntegrand (restrictToDigitInterval v x b δ).v (fun i => Z.F ((restrictToDigitInterval v x b δ).x i)) (restrictToDigitInterval v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else matrixFiltrationRank Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [matrixFiltrationIntegrand, matrixSpanSubspace_eq_matrixSup, restrictToDigitInterval, castIntMatrix, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [int_comb_fromCols_one_eq_sup_pow (V := (Z.F IndexedPartitionFiltration.inducedConstruction).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    ValuedFiltration.zero_filtration_step]
  by_cases h : t ≤ δ
  · simp [h, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem intervalIntegral_local_eq_global_rank {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, localLevelRank Z R v x b r = ∫ r in s..t, matrixFiltrationRank Z v x b r := by
  have statusFlagWeight := cutInput_valid v hx b
  refine intervalIntegral_eq_of_trunc_integrals (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (localLevelRank_antitone Z hℓ R hp v hx b) (matrixFiltrationRank_antitone Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← sat_rank_cutInput_eq_ite Z hℓ R hp v hx b, ← global_integrand_cutInput_eq_ite Z v b]
  · exact (R.scaled_val_sandwich_integrals isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hp _ (statusFlagWeight δ)).1
  · exact matrixFiltrationIntegrand_integrable Z.rep.mass (statusFlagWeight δ).2 _ _
  · rw [integral_sat_rank_eq_global_val Z hℓ R hp (statusFlagWeight δ), ← Z.rep.deg _ (statusFlagWeight δ), integralDegreeFunctional]
    simp only [Finite.of_fintype, ↓reduceDIte, matrixFiltrationIntegrand]
    convert rfl
end Cut

/-- The local saturation rank of an integer matrix combination equals the global rational subspace rank. -/
theorem localLevelRank_zero_eq_global : localLevelRank Z R v x b 0 = matrixFiltrationRank Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (gaussianTailProb (x i).norm (b i - ε) - gaussianTailProb (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_gaussian_tail_left (x i).norm (b i)).sub_const (gaussianTailProb (x i).norm (b i))
  have hf := localLevelRank_antitone Z hℓ R hp v hx b
  have hg := matrixFiltrationRank_antitone Z v (x := x) b
  exact le_antisymm (le_at_zero_of_intervalIntegral_eq hf hg (intervalIntegral_local_eq_global_rank Z hℓ R hp v hx b) hu
      fun _ => globalLevelRank_left_diff_le_sum Z v hx b)
    (le_at_zero_of_intervalIntegral_eq hg hf (fun h => (intervalIntegral_local_eq_global_rank Z hℓ R hp v hx b h).symm) hu
      fun _ => localLevelRank_left_diff_le_sum Z hℓ R hp v hx b)

end Shukta.LocalRankComparison
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ShuktaConstructionData
variable (Z : ShuktaConstructionData)

theorem pair_val_eq_shift_add_excess_integral {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport)
    (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) : Z.Δ ℓ (FiltrationMatrixInput.commonRefinement x x' ϑ) = Z.J (FiltrationMatrixInput.commonRefinement x x' ϑ) := by
  rcases le_total 0 ϑ with h | h
  · exact LocalRankComparison.prime_delta_pair_eq_global_of_nonneg Z hℓ R hx hx' h
  rw [LocalRankComparison.pair_val_flip_shift (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand hx hx',
    LocalRankComparison.pair_val_flip_shift Z.model.densitySubgraph.degree_bounds_at_two_thousand hx hx',
    LocalRankComparison.prime_delta_pair_eq_global_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem prime_delta_has_gaussian_pair_formula {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)) : HasGaussianPairFormula IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ) := by
  intro I x x' ϑ hx hx' hc
  refine (Z.pair_val_eq_shift_add_excess_integral hℓ R hx hx' ϑ).trans ?_
  rw [LocalRankComparison.global_pair_val_eq_shift_add_excess Z hx hx', Z.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport Z.model hx hx' hc]
/-- At every prime ℓ, the local saturation rank of integer matrix combinations matches the global rank. -/
theorem prime_sat_rank_eq_global_rank {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → IndexedPartitionFiltration RichIndex) (b : κ → ℝ) (hx : ∀ i, (x i).HasFiniteFiltrationSupport) :
    R.T.endomorphismRank (R.T.saturateSubspace (SubspaceSystem.Sub.matrixSupSubspace v fun i => R.upperRayWithBot (x i) (b i))) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => (Z.F (x i)).step (b i)) := by
  have h := LocalRankComparison.localLevelRank_zero_eq_global Z hℓ R (Z.prime_delta_has_gaussian_pair_formula hℓ R) v hx b
  simp only [LocalRankComparison.localLevelRank, LocalRankComparison.matrixFiltrationRank, zero_add] at h
  rwa [matrixSpanSubspace_eq_matrixSup]

end ShuktaConstructionData

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ShuktaConstructionData
variable (Z : ShuktaConstructionData)

/-- Prime-local integral realization, equivariant action, and localization morphism for a prime ℓ. -/
structure PrimeLocalData (ℓ : ℕ) where
  R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)
  act : R.T.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  act_unit_equivariant : ∀ (g : finiteRenamingGroup RichIndex) x, x.HasFiniteFiltrationSupport → act.app g (R.U x) = R.U (x.move g.1)
  localizationMorphism : SaturatedSubspaceEmbedding Z.M R.T
  loc_step_eq_limit : ∀ x b, x.HasFiniteFiltrationSupport → localizationMorphism.localSubspaceOrderHom ((Z.F x).step b) = R.upperRayWithBot x b

theorem range_step_pair_eq_gen_steps : Set.range (indexedStepFamily IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.F) = stepSubspaceImage IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

/-- Constructs prime-local integral realization data for every prime ℓ. -/
theorem exists_prime_local_data {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.PrimeLocalData ℓ) := by
  have hu : IsDominatedLocalValuation IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.J (Z.Δ ℓ) := ⟨Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ, Z.model.primeDefectBounds.le ℓ hℓ⟩
  obtain ⟨R⟩ := nonempty_lattice_rep isAdmissibleClass_finiteSupport Z.model hu
  obtain ⟨act, hact⟩ := R.exists_equivariant_group_action isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand
  have hp := Z.prime_delta_has_gaussian_pair_formula hℓ R
  obtain ⟨b, hb⟩ := exists_saturated_subspace_embedding Z.M Z.rep.mass R.T (indexedStepFamily IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.F)
    (fun p => R.upperRayWithBot p.1.1 p.2) (by rw [range_step_pair_eq_gen_steps]; exact Z.gen)
    (fun p => (R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand hp p.1.2 p.2).1)
    ⟨(⟨IndexedPartitionFiltration.inducedConstruction, isAdmissibleClass_finiteSupport.zero⟩, 0), by simp [indexedStepFamily, Z.rep.zero, ValuedFiltration.zero_filtration_step],
      by simp [R.limitStep_zero_eq_ite isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand hp]⟩
    (fun v a => Z.prime_sat_rank_eq_global_rank hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, act_unit_equivariant := hact, localizationMorphism := b, loc_step_eq_limit := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace PrimeLocalData
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)
include hℓ
theorem has_prime_shift_action : D.R.T.IsPadicScalingAt ℓ := D.R.has_prime_shift_action hℓ isAdmissibleClass_finiteSupport Z.model
theorem exists_equivariant_local_action (g : finiteRenamingGroup RichIndex) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.localizationMorphism.localSubspaceOrderHom S) = D.localizationMorphism.localSubspaceOrderHom ((Z.toFilteredSubspaceSystem2.act.hom g).app ι S) := by
  refine D.localizationMorphism.exists_equivariant_local_action Z.rep.mass Z.toFilteredSubspaceSystem2.act Z.toFilteredSubspaceSystem2.subspace_action_preserves_rank D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : IsDominatedLocalValuation IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.J (Z.Δ ℓ) := ⟨Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ, Z.model.primeDefectBounds.le ℓ hℓ⟩
  rw [D.loc_step_eq_limit x c hx]
  erw [Z.toFilteredSubspaceSystem2.realization_step_equivariant g x c hx]
  exact (D.R.act_limitStep_equivariant isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) D.act D.act_unit_equivariant g hx c).trans
    (D.loc_step_eq_limit _ c (isAdmissibleClass_finiteSupport.move hx g.2)).symm
end PrimeLocalData
end ShuktaConstructionData

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace AdelicEntropyBound
universe u
open SubspaceSystem SubspaceSystem.Sub

section PP
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem col_defect_le_int_comb (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).localFiltrationBoxDefect (fun j => v j i) ≤ matrixSupSubspace v U := by
  exact Finset.le_sup (f := fun i => (U i).localFiltrationBoxDefect fun j => v j i) (Finset.mem_univ i)
theorem monomial_span_le_of_forall_map_le {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).localFiltrationBoxDefect (fun j => v j i) ≤ B) : matrixSupSubspace v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem monomial_span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    matrixSupSubspace v U ≤ matrixSupSubspace v V := by
  exact monomial_span_le_of_forall_map_le fun i => (subspace_vector_image_mono _ (h i)).trans (col_defect_le_int_comb v V i)
theorem matrixSup_fromCols_elim (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixSupSubspace (Matrix.fromCols v v') U = matrixSupSubspace v (fun i => U (.inl i)) ⊔ matrixSupSubspace v' fun i => U (.inr i) := by
  refine le_antisymm (monomial_span_le_of_forall_map_le ?_)
    (sup_le (monomial_span_le_of_forall_map_le fun i => col_defect_le_int_comb (Matrix.fromCols v v') U (.inl i))
      (monomial_span_le_of_forall_map_le fun i => col_defect_le_int_comb (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (col_defect_le_int_comb v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (col_defect_le_int_comb v' (fun i => U (.inr i)) i)
theorem vector_image_le_coordinate_pow (v : ρ → R) (U : M.Sub Unit) : U.localFiltrationBoxDefect v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := SubspaceSystem.Sub.mem_subspace_vector_image.1 hx
  exact SubspaceSystem.Sub.mem_subspace_coordinate_power.2 fun i => U.1.smul_mem (v i) hw
theorem mem_int_comb_one_iff [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (matrixSupSubspace (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [SubspaceSystem.Sub.subspace_restrict_le]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert SubspaceSystem.Sub.mem_indexed_subspace_product.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, SubspaceSystem.Sub.mem_indexed_subspace_product.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem int_comb_one_inf_pow_eq [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    matrixSupSubspace (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = matrixSupSubspace 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [SubspaceSystem.Sub.coe_subspace_inf, Submodule.mem_inf, mem_int_comb_one_iff, SubspaceSystem.Sub.mem_subspace_coordinate_power]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem full_col_rank_of_unit_cols [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStdBasisCols v) : IsSplitSurjective v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_sup_le_add_rel (A A' B : M.toSubspaceSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.rel_triangle_bound _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.rel_sup_sup_le A B A') (by simpa [sup_comm] using M.rel_sup_sup_le A' B B)
theorem rel_int_comb_le_sum_rel (v : Matrix ρ κ R) (U : κ → M.toSubspaceSystem.Sub Unit) (B : M.toSubspaceSystem.Sub ρ) :
    M.rel (matrixSupSubspace v U) B ≤ ∑ i, M.rel ((U i).localFiltrationBoxDefect fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).localFiltrationBoxDefect fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).localFiltrationBoxDefect fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.rel_eq_zero_of_le (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (rel_sup_le_add_rel M _ _ B).trans (add_le_add le_rfl ih)
theorem sum_rel_monotone_chain_eq_telescope {A : ℕ → M.toSubspaceSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_eq_zero_of_le le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem box_subspace_eq_int_comb_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    PolynomialFiltrations.coordinateProduct U = matrixSupSubspace (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => mem_int_comb_one_iff.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := SubspaceSystem.Sub.mem_subspace_pullback.1 ((iInf_le _ j : PolynomialFiltrations.coordinateProduct U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine SubspaceSystem.Sub.mem_subspace_pullback.2 ?_
    convert (mem_int_comb_one_iff.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem rank_sup_diff_le_of_le {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    RankedSubspaceSystem.subspaceRank (B ⊔ C) - RankedSubspaceSystem.subspaceRank B ≤ RankedSubspaceSystem.subspaceRank (A ⊔ C) - RankedSubspaceSystem.subspaceRank A := by
  have h1 := RankedSubspaceSystem.subspace_rank_modular B C
  have h2 := RankedSubspaceSystem.subspace_rank_modular A C
  have h3 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (inf_le_inf_right C h)
  linarith
theorem rank_sup_col_defect_diff_le (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.localFiltrationBoxDefect v ≤ B) :
    RankedSubspaceSystem.subspaceRank (B ⊔ U'.localFiltrationBoxDefect v) - RankedSubspaceSystem.subspaceRank B ≤ RankedSubspaceSystem.subspaceRank U' - RankedSubspaceSystem.subspaceRank U := by
  have h1 := rank_sup_diff_le_of_le hB (U'.localFiltrationBoxDefect v)
  rw [sup_eq_right.2 (subspace_vector_image_mono v h)] at h1
  have h2 : RankedSubspaceSystem.subspaceRank U = RankedSubspaceSystem.subspaceRank (U.localFiltrationBoxDefect v) +
      RankedSubspaceSystem.subspaceRank (U ⊓ SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun i (_ : Unit) => v i) ⊥) := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel _ U
  have h3 : RankedSubspaceSystem.subspaceRank U' = RankedSubspaceSystem.subspaceRank (U'.localFiltrationBoxDefect v) +
      RankedSubspaceSystem.subspaceRank (U' ⊓ SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun i (_ : Unit) => v i) ⊥) := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel _ U'
  have h4 := RankedSubspaceSystem.strictMono_subspace_rank.monotone
    (inf_le_inf_right (SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem rank_int_comb_one_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace (1 : Matrix ρ ρ K) U) = ∑ j, RankedSubspaceSystem.subspaceRank (U j) := by
  have e : matrixSupSubspace (1 : Matrix ρ ρ K) U =
      (SubspaceSystem.Sub.indexedSubspaceProduct U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    SubspaceSystem.Sub.subspace_restrict_le 1 U
  have hp : (matrixSupSubspace (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = SubspaceSystem.Sub.indexedSubspaceProduct U := by
    rw [e]
    refine (SubspaceSystem.Sub.subspace_map_map_eq_mul _ _ _).trans ?_
    convert SubspaceSystem.Sub.subspace_map_one (SubspaceSystem.Sub.indexedSubspaceProduct U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← RankedSubspaceSystem.subspace_rank_product_eq_sum U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact RankedSubspaceSystem.subspace_rank_matrix_map_le _ _
  · rw [← hp]
    exact RankedSubspaceSystem.subspace_rank_matrix_map_le _ _
end RankedSubspaceSystem

end AdelicEntropyBound
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace AdelicEntropyBound
open SubspaceSystem SubspaceSystem.Sub

theorem integral_le_mul_antitone_of_diff {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (hNonnegativeOrCompatible : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hComparisonUpperBound : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => hNonnegativeOrCompatible a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, hComparisonUpperBound⟩)]
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def levelSubspace (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  matrixSupSubspace (castIntMatrix K v) fun i => (y i).step (a - β i)

theorem matrixFiltrationIntegrand_eq_val_sub (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    matrixFiltrationIntegrand v y β a = RankedSubspaceSystem.subspaceRank (levelSubspace v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold matrixFiltrationIntegrand levelSubspace
  rw [matrixSpanSubspace_eq_matrixSup]
theorem levelSubspace_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (levelSubspace v y β) := by
  exact fun a a' hLevelLe => monomial_span_mono _ fun i => (y i).anti (by linarith)
theorem step_col_defect_le_levelSubspace (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).localFiltrationBoxDefect (fun j => (v j i : K)) ≤ levelSubspace v y β a := by
  exact col_defect_le_int_comb (M := M.toSubspaceSystem) (castIntMatrix K v) (fun i => (y i).step (a - β i)) i
/-- Bounds a convex subgradient coordinate by an antitone majorant of the shifted rank increment. -/
theorem subgrad_le_of_step_shift_bound [DecidableEq ρ] (hm : M.totalValuation = 1) {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (hSubgradBound : ∀ β', matrixFiltrationDegree v y β + ∑ i, sh i * (β' i - β i) ≤ matrixFiltrationDegree v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (hNonnegativeOrCompatible : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).localFiltrationBoxDefect (fun j => (v j k : K)) ≤ levelSubspace v y β a)
    (h₂ : ∀ a, c < a → RankedSubspaceSystem.subspaceRank (M := M)
      (levelSubspace v y β a ⊔ ((y k).step (a - δ - β k)).localFiltrationBoxDefect fun j => (v j k : K)) -
      RankedSubspaceSystem.subspaceRank (levelSubspace v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, RankedSubspaceSystem.subspaceRank (levelSubspace v y β' a) ≤
      RankedSubspaceSystem.subspaceRank (levelSubspace v y β a ⊔ ((y k).step (a - δ - β k)).localFiltrationBoxDefect fun j => (v j k : K)) := fun a =>
    RankedSubspaceSystem.strictMono_subspace_rank.monotone <| monomial_span_le_of_forall_map_le fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (step_col_defect_le_levelSubspace v y β a i).trans le_sup_left
  have hi := integral_le_mul_antitone_of_diff
    ((matrixFiltrationIntegrand_integrable hm statusFlagWeight y β').sub (matrixFiltrationIntegrand_integrable hm statusFlagWeight y β)) hg hNonnegativeOrCompatible hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, matrixFiltrationIntegrand_eq_val_sub]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, matrixFiltrationIntegrand_eq_val_sub]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (matrixFiltrationIntegrand_integrable hm statusFlagWeight y β') (matrixFiltrationIntegrand_integrable hm statusFlagWeight y β)] at hi
  have := hSubgradBound β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold matrixFiltrationDegree at this
  exact le_of_mul_le_mul_right (by linarith) hδ
/-- Ascending chain of subspaces from a box of filtration steps to ⊤ by adjoining columns of v. -/
structure SubspaceSpanChain [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = matrixSupSubspace 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ localFiltrationBoxDefect (fun j => (v j i : K)) ⊤
  last : S n = ⊤

/-- Filtration column vector pairing ξ-scaled base filtrations with zero filtrations on matrix columns. -/
def scaledFiltrationCols (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

/-- Shift vector pairing negatively scaled base levels with stepped column shifts -ϑ(i+1). -/
def scaledShiftCols (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem hasStdBasisCols_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    HasStdBasisCols (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem fromCols_one_left_col_cast [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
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
theorem col_defect_top_le_chain_succ (i : Fin n) : localFiltrationBoxDefect (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_chain_rank_increments_eq_card (hm : M.totalValuation = 1) :
    ∑ k, Sum.elim (fun j => RankedSubspaceSystem.subspaceRank ((y j).step (b j)))
      (fun i : Fin n => RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => RankedSubspaceSystem.subspaceRank (S i)) n
  rw [h.last, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hm, mul_one, h.zero, rank_int_comb_one_eq_sum, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ hStepNonneg

theorem chain_le_levelSubspace_of_le_neg {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ levelSubspace (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (monomial_span_le_of_forall_map_le fun j => ?_)
    have hj := step_col_defect_le_levelSubspace (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inl j)
    rw [fromCols_one_left_col_cast] at hj
    simp only [scaledFiltrationCols, scaledShiftCols, Sum.elim_inl, ValuedFiltration.smul_filtration_step hξ] at hj
    refine (subspace_vector_image_mono _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := step_col_defect_le_levelSubspace (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - scaledShiftCols n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [scaledShiftCols, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show scaledFiltrationCols n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, ValuedFiltration.zero_filtration_step, if_pos hz] at hc
variable (hm : M.totalValuation = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hSubgradBound : ∀ β', matrixFiltrationDegree (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) +
      ∑ i, sh i * (β' i - scaledShiftCols n b ξ ϑ i) ≤
    matrixFiltrationDegree (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) β')
include hm hSubgradBound

theorem subgrad_right_le_chain_rank_diff (i : Fin n) : sh (.inr i) ≤ RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i) := by
  have hD0 : 0 ≤ RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i) :=
    sub_nonneg.2 (RankedSubspaceSystem.strictMono_subspace_rank.monotone (h.chain_step_le_succ i))
  refine (subgrad_le_of_step_shift_bound
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (hasStdBasisCols_fromCols_one v) hSubgradBound (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    hStepNonneg (fun a ha => (subspace_vector_image_mono _ le_top).trans ((h.col_defect_top_le_chain_succ i).trans
      (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (RankedSubspaceSystem.strictMono_subspace_rank.monotone (sup_le_sup_left (subspace_vector_image_mono _ le_top) _)) _).trans
      ((rank_sup_diff_le_of_le (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg i.isLt.le ha') (localFiltrationBoxDefect (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - scaledShiftCols n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [scaledShiftCols, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show scaledFiltrationCols n y ξ (.inr i) = 0 from rfl, ValuedFiltration.zero_filtration_step, if_neg hz,
      sup_eq_left.2 ((subspace_vector_image_mono _ bot_le).trans
        (step_col_defect_le_levelSubspace (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inr i)))]
    simp
theorem subgrad_left_le_shifted_step_rank (j : ρ) : sh (.inl j) ≤ RankedSubspaceSystem.subspaceRank ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (subgrad_le_of_step_shift_bound (g := fun a => RankedSubspaceSystem.subspaceRank ((y j).step ((a - scaledShiftCols n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (hasStdBasisCols_fromCols_one v) hSubgradBound (.inl j)
    (fun a a' hLevelLe => RankedSubspaceSystem.strictMono_subspace_rank.monotone ((y j).anti (by gcongr)))
    (fun a => RankedSubspaceSystem.subspace_rank_nonneg _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := step_col_defect_le_levelSubspace (Matrix.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inl j)
    simp only [scaledFiltrationCols, Sum.elim_inl, ValuedFiltration.smul_filtration_step hξ] at hb ⊢
    exact rank_sup_col_defect_diff_le _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [scaledShiftCols, Sum.elim_inl]
    field_simp
    ring
end SubspaceSpanChain

theorem tendsto_step_rank_sub_exp_neg (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => RankedSubspaceSystem.subspaceRank (y.step (b - c / Real.exp t))) atTop
      (𝓝 (RankedSubspaceSystem.subspaceRank (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hanti
  rwa [e] at this
end AdelicEntropyBound
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace AdelicEntropyBound
open SubspaceSystem SubspaceSystem.Sub

section Closed
variable {T : ClosedSubspaceSystem} {ρ : Type} [Fintype ρ]

theorem col_defect_mem_C (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.localFiltrationBoxDefect v ∈ T.C ρ :=
  T.map_mem_closed _ U h
theorem base_pow_mem_closed : T.o ∈ T.C Unit := by
  simpa only [ClosedSubspaceSystem.subspace_pow_unit_eq] using ClosedSubspaceSystem.base_pow_mem_closed (T := T) (ι := Unit)
theorem approx_tensor_pow_col_defect_comm (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.approx_tensor_pow t (U.localFiltrationBoxDefect v) = (T.approx_tensor_pow t U).localFiltrationBoxDefect v :=
  ClosedSubspaceSystem.shift_map_closed t _ h
theorem rel_pure_cutoff_eq_shift {P P' V : T.Sub ρ} (hP : T.IsSaturatedSubspace P) (hP' : T.IsSaturatedSubspace P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hStepNonneg : 0 ≤ ϑ) : T.rel P' (T.truncateAtLevel ϑ (P ⊔ V)) =
      T.rel (T.approx_tensor_pow φ P') (P ⊔ (T.approx_tensor_pow φ V ⊔ T.approx_tensor_pow (φ + ϑ) (T.o.pow ρ))) := by
  have ho := ClosedSubspaceSystem.base_pow_mem_closed (T := T) (ι := ρ)
  have hSumResultsCompatible := (T.C ρ).sup_mem hP.1 hV
  rw [ClosedSubspaceSystem.truncateAtLevel, ← ClosedSubspaceSystem.rel_shift_closed_eq φ hP'.1 ((T.C ρ).sup_mem hSumResultsCompatible (T.shift_mem_closed ϑ _ ho)),
    ClosedSubspaceSystem.shift_sup_closed φ hSumResultsCompatible (T.shift_mem_closed ϑ _ ho), ClosedSubspaceSystem.shift_sup_closed φ hP.1 hV, ← ClosedSubspaceSystem.shift_add_closed φ ϑ ho,
    sup_assoc]
  refine T.rel_eq_of_inf_eq ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((ClosedSubspaceSystem.shift_le_shift_iff_closed φ hV ho).2 hVo)
    (ClosedSubspaceSystem.shift_anti_closed (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((ClosedSubspaceSystem.shift_le_shift_iff_closed φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.approx_tensor_pow (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.approx_tensor_pow (ϑ * (n + 1)) (T.o.pow ρ)

/-- Telescopes prime-local cutoff defects along an ascending chain of pure subspaces. -/
theorem sum_rel_chain_cutoff_le_rel_low {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.IsSaturatedSubspace (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (hColLeChainSucc : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hStepNonneg : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.approx_tensor_pow (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.truncateAtLevel ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := ClosedSubspaceSystem.base_pow_mem_closed (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.approx_tensor_pow (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.approx_tensor_pow (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have hPointwiseTermControl : ∀ i : Fin n, T.rel (P (i + 1)) (T.truncateAtLevel ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg hStepNonneg (by positivity)
    have hTorsionOrPointwiseSum : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [rel_pure_cutoff_eq_shift (hP i) (hP (i + 1)) (hV i) ((hColLeChainSucc i).trans (hP _).2.1) hφ hStepNonneg, hFs,
      sup_comm (F _), T.rel_sup_right_eq]
    refine T.rel_le_rel_of_right_ge _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.shift_le_self_of_nonneg _ (mul_nonneg hStepNonneg (by positivity)) _ (hV j)).trans
          ((hColLeChainSucc j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (hV j) ho).2 ((hColLeChainSucc j).trans (hP _).2.1)).trans
            (ClosedSubspaceSystem.shift_anti_closed ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (ClosedSubspaceSystem.shift_anti_closed (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.shift_le_self_of_nonneg _ (mul_nonneg hStepNonneg (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => hPointwiseTermControl i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, sum_rel_monotone_chain_eq_telescope _ hmono n, h0,
    ← T.rel_sup_right_eq B]
  exact T.rel_le_rel_of_left_le hlast _
theorem col_defect_loc_le_loc_col_defect {M : RankedSubspaceSystem.{0} ℚ} (b : SaturatedSubspaceEmbedding M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.localSubspaceOrderHom U).localFiltrationBoxDefect v ≤ b.localSubspaceOrderHom (U.localFiltrationBoxDefect fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : ShuktaConstructionData} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem global_val_eq_int_matrix_degree {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) :
    Z.J s = matrixFiltrationDegree s.v (fun i => Z.F (s.x i)) s.β :=
  ((integralDegreeFunctional_eq_degree Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem exists_lub_of_parametric_range {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.approx_tensor_pow (-a) (D.localizationMorphism.localSubspaceOrderHom (levelSubspace s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (matrixSupSubspace s.v fun i => D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.localizationMorphism.localSubspaceOrderHom (levelSubspace s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.IsSaturatedSubspace (A a) := fun a => by rw [hA]; exact (D.localizationMorphism.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.localizationMorphism.localSubspaceOrderHom.monotone (levelSubspace_antitone _ _ _ h)
  have rk : ∀ b, D.R.T.endomorphismRank (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      matrixFiltrationIntegrand s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [AdelicEntropyBound.matrixFiltrationIntegrand_eq_val_sub, hA, (D.localizationMorphism.pure _).2]
  have int : Integrable fun b => D.R.T.endomorphismRank (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using matrixFiltrationIntegrand_integrable Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, integerMatrixDegreeDefect⟩ := ClosedSubspaceSystem.exists_lattice_closedSup_integral pure anti int
  have hFiniteRestrictedSum : n ∈ D.R.T.C ρ := D.R.T.lattice_le_closed ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : matrixSupSubspace s.v (fun i => D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine monomial_span_le_of_forall_map_le fun i => ?_
    have hx := hs.1 i
    have csup := D.R.unitSubspace_is_sup_shifted_limitStep isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hx
    have mem : ∀ b, D.R.upperRayWithBot (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.loc_step_eq_limit _ b hx]
      exact (D.localizationMorphism.pure _).1.1
    have hn' := D.R.T.shift_mem_closed (s.β i) n hFiniteRestrictedSum
    have hColDefectLeShift : (D.R.U (s.x i)).localFiltrationBoxDefect (fun j => s.v j i) ≤ D.R.T.approx_tensor_pow (s.β i) n := by
      refine subspace_map_le_iff_le_pullback.2 ((csup.2.2 _ (D.R.T.inf_comap_mem_closed _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (subspace_map_le_iff_le_pullback.1 ?_))).trans
          inf_le_right)
      change (D.R.T.approx_tensor_pow (-b) (D.R.upperRayWithBot (s.x i) b)).localFiltrationBoxDefect (fun j => s.v j i) ≤ _
      have col : (D.R.upperRayWithBot (s.x i) b).localFiltrationBoxDefect (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.loc_step_eq_limit _ b hx, hA]
        refine (col_defect_loc_le_loc_col_defect D.localizationMorphism _ _).trans (D.localizationMorphism.localSubspaceOrderHom.monotone ?_)
        simpa only [add_sub_cancel_right] using
          step_col_defect_le_levelSubspace s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← approx_tensor_pow_col_defect_comm (-b) _ (mem b)]
      refine ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (col_defect_mem_C _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, ClosedSubspaceSystem.shift_add_closed _ _ (pure _).1]
      exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (D.R.T.shift_mem_closed _ _ (pure _).1) hFiniteRestrictedSum).2 (sup.2.1 _ ⟨_, rfl⟩)
    have perturbed_sample_uniformity_and_error := (ClosedSubspaceSystem.shift_le_shift_iff_closed (-s.β i) (col_defect_mem_C _ (hU i)) hn').2 hColDefectLeShift
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ hFiniteRestrictedSum, neg_add_cancel, ClosedSubspaceSystem.shift_zero_closed hFiniteRestrictedSum] at perturbed_sample_uniformity_and_error
    exact (approx_tensor_pow_col_defect_comm _ _ (hU i)).ge.trans perturbed_sample_uniformity_and_error
  have hSpanningFamily : matrixSupSubspace s.v (fun i => D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toShiftedLatticeSystem.matrixSupSubspace_mem_lattice (full_col_rank_of_unit_cols hs.2) fun i => ClosedSubspaceSystem.shift_mem_lattice _ (D.R.mem_unit_sublattice (hs.1 i))
  have hvol : D.R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = Z.J s := by
    rw [integerMatrixDegreeDefect, global_val_eq_int_matrix_degree hs, matrixFiltrationDegree]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (matrixSupSubspace s.v fun i => D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ hSpanningFamily).2⟩)
      (D.R.T.rel_triangle_bound _ _ _)
  have e := ClosedSubspaceSystem.signedRelRank_eq_defect_sub hn hSpanningFamily
  rw [ClosedSubspaceSystem.signedRelRank, D.R.T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end AdelicEntropyBound
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace AdelicEntropyBound
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem continuous_matrix_entropy_bound : Continuous (weightedLogEntropy v) := by
  unfold weightedLogEntropy
  fun_prop
/-- Compact polytope of nonnegative row-stochastic matrices supported on v with column sums bounded by sh. -/
def admissibleWeightSet (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧
    ∀ i, ∑ j, w j i ≤ sh i}

theorem isClosed_admissibleWeightSet (sh : κ → ℝ) : IsClosed (admissibleWeightSet v sh) := by
  have e : ∀ j i, Continuous fun w : Matrix ρ κ ℝ => w j i := fun j i =>
    continuous_id.matrix_elem j i
  simp only [admissibleWeightSet, Set.setOf_and, Set.setOf_forall]
  exact .inter (isClosed_iInter fun j => isClosed_iInter fun i =>
    isClosed_le continuous_const (e j i)) (.inter (isClosed_iInter fun j =>
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (e j i) continuous_const)
    (.inter (isClosed_iInter fun j => isClosed_eq (continuous_finset_sum _ fun i _ => e j i)
    continuous_const) (isClosed_iInter fun i =>
    isClosed_le (continuous_finset_sum _ fun j _ => e j i) continuous_const)))
theorem isCompact_admissibleWeightSet (sh : κ → ℝ) : IsCompact (admissibleWeightSet v sh) :=
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)
    ).of_isClosed_subset (isClosed_admissibleWeightSet v sh) fun w hw =>
    Set.mem_univ_pi.2 fun j => Set.mem_univ_pi.2 fun i => ⟨hw.1 j i,
    (Finset.single_le_sum (fun i _ => hw.1 j i) (Finset.mem_univ i)).trans (hw.2.2.1 j).le⟩
variable {v}

theorem mem_admissibleWeightSet_of_le {sh upperBoundVec : κ → ℝ} {w : Matrix ρ κ ℝ} (h : IsTransportWeight v sh w)
    (le : ∀ i, sh i ≤ upperBoundVec i) :
    w ∈ admissibleWeightSet v upperBoundVec :=
  ⟨h.nonneg, h.supp, h.row, fun i => (h.col i).trans_le (le i)⟩
theorem weight_valid_of_mem_admissibleSet {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ)
    {w : Matrix ρ κ ℝ}
    (h : w ∈ admissibleWeightSet v sh) : IsTransportWeight v sh w := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => h.2.2.2 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h.2.2.2 i) ?_) i (Finset.mem_univ i)⟩
  rw [Finset.sum_comm]
  simpa [h.2.2.1] using hs
/-- Compactness extraction of an admissible weight matrix bounding a family of defect values by entropy. -/
theorem exists_admissible_weight_entropy_sup {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ)
    (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ admissibleWeightSet v fun i => sh i + ε,
      d a ≤ ENNReal.ofReal (weightedLogEntropy v w) + ENNReal.ofReal ε) :
    ∃ w, IsTransportWeight v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (weightedLogEntropy v w) := by
  have key : ∀ a, ∃ w ∈ admissibleWeightSet v sh, d a ≤ ENNReal.ofReal (weightedLogEntropy v w) := by
    intro a
    let t : ℕ → Set (Matrix ρ κ ℝ) := fun n =>
      admissibleWeightSet v (fun i => sh i + 1 / ((n : ℝ) + 1)) ∩
      {w | d a ≤ ENNReal.ofReal (weightedLogEntropy v w) + ENNReal.ofReal (1 / ((n : ℝ) + 1))}
    have hClosedApproxSet : ∀ n, IsClosed (t n) := fun n => (isClosed_admissibleWeightSet v _).inter (isClosed_le
      continuous_const ((ENNReal.continuous_ofReal.comp (continuous_matrix_entropy_bound v)).add
      continuous_const))
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n w ⟨⟨h0, h1, h2, h3⟩, h4⟩ => have hle := Nat.one_div_le_one_div (α := ℝ) n.le_succ
        ⟨⟨h0, h1, h2, fun i => (h3 i).trans (by linarith)⟩,
        h4.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hle))⟩)
      (fun n => h a _ (by positivity))
      ((isCompact_admissibleWeightSet v _).of_isClosed_subset (hClosedApproxSet 0) Set.inter_subset_left) hClosedApproxSet
    rw [Set.mem_iInter] at hw
    refine ⟨w, ⟨(hw 0).1.1, (hw 0).1.2.1, (hw 0).1.2.2.1, fun i => ?_⟩,
      ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_⟩
    · by_contra hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hc))
      linarith [(hw n).1.2.2.2 i]
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
      exact (hw n).2.trans (add_le_add le_rfl
        ((ENNReal.ofReal_le_ofReal hn.le).trans ENNReal.ofReal_coe_nnreal.le))
  obtain ⟨weightOffset, hw0, -⟩ := key (Classical.arbitrary A)
  obtain ⟨w, hw, hmax⟩ := (isCompact_admissibleWeightSet v sh).exists_isMaxOn ⟨weightOffset, hw0⟩
    (continuous_matrix_entropy_bound v).continuousOn
  refine ⟨w, weight_valid_of_mem_admissibleSet hs hw, fun a => ?_⟩
  obtain ⟨u, hu, hd⟩ := key a
  exact hd.trans (ENNReal.ofReal_le_ofReal (isMaxOn_iff.1 hmax u hu))
end AdelicEntropyBound
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace AdelicEntropyBound
open SubspaceSystem SubspaceSystem.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def presentedSubspaceSystem (x : ρ → IndexedPartitionFiltration RichIndex) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    FiltrationMatrixInput RichIndex ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).scaleFiltration ξ) fun _ => IndexedPartitionFiltration.inducedConstruction, scaledShiftCols n b ξ ϑ⟩

/-- Exponential of a real number packaged as a nonnegative real. -/
def expNNReal (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem expNNReal_ne_zero (t : ℝ) : expNNReal t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem rel_inf_right_le {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.toRelativeRankSubspaceSystem.rel_eq_of_inf_eq ?_) (T.toRelativeRankSubspaceSystem.rel_le_rel_of_left_le inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem rel_cutoff_left_eq {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.truncateAtLevel φ A) (T.truncateAtLevel φ B) = T.rel A (T.truncateAtLevel φ B) := by
  rw [ClosedSubspaceSystem.truncateAtLevel, sup_comm]
  exact T.toRelativeRankSubspaceSystem.rel_sup_eq_of_le (le_sup_right : _ ≤ B ⊔ _) A
variable {Z : ShuktaConstructionData} {x : ρ → IndexedPartitionFiltration RichIndex} (hx : ∀ j, (x j).HasFiniteFiltrationSupport) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : SubspaceSpanChain (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hStepNonneg : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem chainInput_valid (t : ℝ) : (presentedSubspaceSystem x b v (Real.exp t) ϑ).IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport := by
  refine ⟨?_, hasStdBasisCols_fromCols_one v⟩
  rintro (j | i)
  · exact isAdmissibleClass_finiteSupport.scale (hx j) (Real.exp_pos t)
  · exact isAdmissibleClass_finiteSupport.zero
omit [Fintype ρ] in
include hx in
theorem realization_chainInput_eq_scaledCols (t : ℝ) :
    (fun i => Z.F ((presentedSubspaceSystem x b v (Real.exp t) ϑ).x i)) = scaledFiltrationCols n (fun j => Z.F (x j)) (expNNReal t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model (hx j) (expNNReal_ne_zero t)
  · exact Z.rep.zero
section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)

/-- Sum of prime-local cutoff index defects along a subspace span chain at parameter ϑ. -/
def shiftedChainDefectSum (D : Z.PrimeLocalData ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.localizationMorphism.localSubspaceOrderHom (S (i + 1)))
    (D.R.T.truncateAtLevel ϑ (D.localizationMorphism.localSubspaceOrderHom (S i) ⊔ localFiltrationBoxDefect (fun j => v j i) D.R.T.o))

/-- Sum of prime-local cutoff defects between approximating steps and limiting steps at time t. -/
def approxStepDefectSum (D : Z.PrimeLocalData ℓ) (x : ρ → IndexedPartitionFiltration RichIndex) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.approxStep (x j) (b j) t) (D.R.T.truncateAtLevel φ (D.R.upperRayWithBot (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_approxStepDefectSum_zero (φ : ℝ) : Tendsto (approxStepDefectSum D x b φ) atTop (𝓝 0) := by
  unfold approxStepDefectSum
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (ClosedSubspaceSystem.closedInf_spec_antitone_curve (fun t => (D.R.T.C Unit).inf_mem base_pow_mem_closed
      (D.R.T.shift_mem_closed _ _ (D.R.mem _ (isAdmissibleClass_finiteSupport.scale (hx j) (Real.exp_pos t)))))
      (D.R.approxStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem tendsto_shiftedChainDefectSum_atTop : Tendsto (shiftedChainDefectSum D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.localizationMorphism.localSubspaceOrderHom (S (i + 1)))
    (D.localizationMorphism.localSubspaceOrderHom (S i) ⊔ localFiltrationBoxDefect (fun j => v j i) D.R.T.o))) := by
  unfold shiftedChainDefectSum
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (ClosedSubspaceSystem.tendsto_rel_truncateAtLevel (D.localizationMorphism.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.localizationMorphism.pure _).1.1
    (col_defect_mem_C _ base_pow_mem_closed))).congr fun φ => rel_cutoff_left_eq φ _ _
include hx h in
theorem rel_chainInput_inf_o_le_approxDefect (hStepNonneg : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((matrixSupSubspace (presentedSubspaceSystem x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.approx_tensor_pow (-(presentedSubspaceSystem x b v (Real.exp t) ϑ).β i)
        (D.R.U ((presentedSubspaceSystem x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.localizationMorphism.localSubspaceOrderHom (S 0)) (fun i : Fin n => localFiltrationBoxDefect (fun j => v j i) D.R.T.o) ϑ) ≤
        approxStepDefectSum D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := base_pow_mem_closed
  set A₁ := matrixSupSubspace (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.approx_tensor_pow (Real.exp t * b j) (D.R.U ((x j).scaleFiltration (Real.exp t))) with hA₁
  set A₂ := matrixSupSubspace v fun i : Fin n => D.R.T.approx_tensor_pow (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.localizationMorphism.localSubspaceOrderHom (S 0)) (fun i : Fin n => localFiltrationBoxDefect (fun j => v j i) D.R.T.o) ϑ
  have hColPartLeOPow : A₂ ≤ D.R.T.o.pow ρ := monomial_span_le_of_forall_map_le fun i => (vector_image_le_coordinate_pow _ _).trans
    ((ClosedSubspaceSystem.shift_pow_closed _ ho).symm.le.trans (D.R.T.shift_le_self_of_nonneg _ (by positivity) _ ClosedSubspaceSystem.base_pow_mem_closed))
  have hColPartLeLow : A₂ ≤ L := monomial_span_le_of_forall_map_le fun i => by
    rw [← approx_tensor_pow_col_defect_comm _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (matrixSup_fromCols_elim _ _ _).trans ?_
        simp only [hA₁, hA₂, presentedSubspaceSystem, scaledShiftCols, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.toRelativeRankSubspaceSystem.rel_le_rel_of_left_le (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ hColPartLeOPow, sup_comm])) _).trans
          (rel_sup_le_add_rel _ _ _ _)
    _ = D.R.T.rel (matrixSupSubspace 1 fun j => D.R.approxStep (x j) (b j) t) L := by
        rw [D.R.T.rel_eq_zero_of_le hColPartLeLow, add_zero, hA₁, int_comb_one_inf_pow_eq]
        rfl
    _ ≤ _ := (rel_int_comb_le_sum_rel _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.toRelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ ?_).trans
          ((D.R.T.toRelativeRankSubspaceSystem.rel_map_map_eq_rel_sup_kernel _ _ _).trans_le
            (D.R.T.toRelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ le_sup_left))
        rw [ClosedSubspaceSystem.truncateAtLevel, SubspaceSystem.Sub.subspace_map_sup]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.loc_step_eq_limit _ _ (hx j)]
          refine (col_defect_loc_le_loc_col_defect D.localizationMorphism (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.localizationMorphism.localSubspaceOrderHom.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            col_defect_le_int_comb (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [ClosedSubspaceSystem.subspace_pow_unit_eq, ClosedSubspaceSystem.shift_pow_closed _ ho]
          exact vector_image_le_coordinate_pow _ _)
include hx h hStepNonneg hℓ in
/-- Bounds the prime-local shifted chain defect sum by the valuation gap plus the approximation defect. -/
theorem shiftedChainDefectSum_le_val_diff_add (t : ℝ) : shiftedChainDefectSum D v S ϑ ≤
    ENNReal.ofReal (Z.J (presentedSubspaceSystem x b v (Real.exp t) ϑ) - Z.Δ ℓ (presentedSubspaceSystem x b v (Real.exp t) ϑ)) +
      approxStepDefectSum D x b (ϑ * (n + 1)) t := by
  have hs : (presentedSubspaceSystem x b v (Real.exp t) ϑ).IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport := chainInput_valid hx t
  obtain ⟨B, hUniformUpperOrConvexity, hB⟩ := exists_lub_of_parametric_range hℓ D hs
  rw [realization_chainInput_eq_scaledCols hx t] at hUniformUpperOrConvexity
  have hLocChainPure : ∀ k, D.R.T.IsSaturatedSubspace (D.localizationMorphism.localSubspaceOrderHom (S k)) := fun k => (D.localizationMorphism.pure _).1
  have hColLeChainSucc : ∀ i : Fin n, localFiltrationBoxDefect (fun j => v j i) D.R.T.o ≤ D.localizationMorphism.localSubspaceOrderHom (S (i + 1)) := fun i => by
    rw [← subspace_pow_unit_eq D.R.T.o, ← D.localizationMorphism.local_subspace_map_top Z.rep.mass]
    exact (col_defect_loc_le_loc_col_defect D.localizationMorphism _ _).trans (D.localizationMorphism.localSubspaceOrderHom.monotone (h.col_defect_top_le_chain_succ i))
  have hB' : ∀ k ≤ n, D.R.T.approx_tensor_pow (ϑ * k) (D.localizationMorphism.localSubspaceOrderHom (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.shift_le_self_of_nonneg _ hk₀ _ (hLocChainPure k).1).trans (hLocChainPure k).2.1)
    have hk₁ := hUniformUpperOrConvexity (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (hLocChainPure k).1 (D.localizationMorphism.pure _).1.1).2
      (D.localizationMorphism.localSubspaceOrderHom.monotone (h.chain_le_levelSubspace_of_le_neg (expNNReal_ne_zero t) hStepNonneg hk le_rfl))) hk₁
  have hle := sum_rel_chain_cutoff_le_rel_low hLocChainPure (fun i k hik hk => D.localizationMorphism.localSubspaceOrderHom.monotone (h.mono hik hk))
    (fun _ => col_defect_mem_C _ base_pow_mem_closed) hColLeChainSucc hStepNonneg.le hB'
  exact hle.trans ((D.R.T.toRelativeRankSubspaceSystem.rel_triangle_bound _ _ _).trans
    (add_le_add ((rel_inf_right_le _ _ _).trans hB.le) (rel_chainInput_inf_o_le_approxDefect (D := D) hx h hStepNonneg.le t)))
end Local

include hx h hStepNonneg in
/-- Produces an ε-relaxed admissible weight matrix bounding a finite prime sum of shifted chain defects. -/
theorem exists_eps_weight_finset_prime_bound (D : ∀ ℓ : Nat.Primes, Z.PrimeLocalData ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ admissibleWeightSet (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => RankedSubspaceSystem.subspaceRank ((Z.F (x j)).step (b j)))
        (fun i : Fin n => RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * shiftedChainDefectSum (D ℓ) v S ϑ ≤
        ENNReal.ofReal (weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hEventuallySumSmall := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (tendsto_approxStepDefectSum_zero (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (hEventuallySumSmall.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (tendsto_step_rank_sub_exp_neg (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := presentedSubspaceSystem x b v (Real.exp t) ϑ
  have hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport := chainInput_valid hx t
  obtain ⟨sh, w, hSubgradBound, hw, hAdelicStarBound⟩ := Z.model.primeDefectBounds.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have hScaledSubgrad : ∀ β', matrixFiltrationDegree (Matrix.fromCols 1 v) (scaledFiltrationCols n (fun j => Z.F (x j)) (expNNReal t))
      (scaledShiftCols n b (expNNReal t) ϑ) + ∑ i, sh i * (β' i - scaledShiftCols n b (expNNReal t) ϑ i) ≤
        matrixFiltrationDegree (Matrix.fromCols 1 v) (scaledFiltrationCols n (fun j => Z.F (x j)) (expNNReal t)) β' := fun β' => by
    have e := hSubgradBound β'
    dsimp only at e
    rw [global_val_eq_int_matrix_degree hs, global_val_eq_int_matrix_degree (s := s.withShifts β') hs] at e
    rw [← realization_chainInput_eq_scaledCols hx t]
    exact e
  refine ⟨w, mem_admissibleWeightSet_of_le hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.subgrad_left_le_shifted_step_rank (expNNReal_ne_zero t) hStepNonneg Z.rep.mass hScaledSubgrad j).trans (ht₂ j).le
    · exact (h.subgrad_right_le_chain_rank_diff (expNNReal_ne_zero t) hStepNonneg Z.rep.mass hScaledSubgrad i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * approxStepDefectSum (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.primeDefectBounds.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact shiftedChainDefectSum_le_val_diff_add (D := D ℓ) hx h hStepNonneg ℓ.2 t
    _ ≤ ENNReal.ofReal (weightedLogEntropy _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            hAdelicStarBound)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end AdelicEntropyBound
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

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
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext hxb
  have run : AdelicEntropyBound.SubspaceSpanChain (fun j => Z.F (x j)) b v S :=
    ⟨h0.trans (AdelicEntropyBound.box_subspace_eq_int_comb_one _), hS, hn⟩
  obtain ⟨w, hw, hd⟩ := AdelicEntropyBound.exists_admissible_weight_entropy_sup (run.sum_chain_rank_increments_eq_card Z.rep.mass).le
    (fun a : Finset Nat.Primes × ℝ => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) *
      AdelicEntropyBound.shiftedChainDefectSum (D ℓ) v S (Real.exp a.2))
    fun a _ hε => AdelicEntropyBound.exists_eps_weight_finset_prime_bound hx run (Real.exp_pos _) D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun P => le_of_tendsto' (tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul
    ((AdelicEntropyBound.tendsto_shiftedChainDefectSum_atTop (D ℓ)).comp Real.tendsto_exp_atTop) (.inr ENNReal.ofReal_ne_top))
    fun t => hd (P, t)
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Shukta

theorem ValuedFiltration.filtration_mean_modular {L : Type*} [NormalizedCompleteValuedLattice L] (y y' : ValuedFiltration L) :
    (y ⊔ y').slopeMoment + (y ⊓ y').slopeMoment = y.slopeMoment + y'.slopeMoment := by
  simp only [ValuedFiltration.slope_moment_eq_integral_strict_center, ← integral_add (ValuedFiltration.integrable_val_step_sub_strict_baseline _) (ValuedFiltration.integrable_val_step_sub_strict_baseline _)]
  congr 1; funext a; have := ContinuousValuedLattice.val_sup_add_val_inf (y.step a) (y'.step a); simp only [ValuedFiltration.step_sup_filtrations, ValuedFiltration.step_inf_filtrations]; linarith

theorem ValuedFiltration.filtration_sup_inf_zero_distrib {L : Type*} [NormalizedCompleteValuedLattice L] (y y' : ValuedFiltration L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [ValuedFiltration.step_inf_filtrations, ValuedFiltration.step_sup_filtrations, ValuedFiltration.zero_filtration_step]; split_ifs <;> simp

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem IsClosedSup.eq_of_same_limit_data {s : Set (T.Sub ι)} (h : T.IsClosedSup s S) (h' : T.IsClosedSup s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem defect_sup_add_inf (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (S ⊔ S') + T.toShiftedLatticeSystem.integerMatrixDegreeDefect (S ⊓ S') = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S + T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' :=
  T.toShiftedLatticeSystem.defect_sup_add_inf ⟨S, hS⟩ ⟨S', hS'⟩

private theorem approx_tensor_pow_preserves_lub (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.IsClosedSup s S) :
    T.IsClosedSup ((fun A => T.approx_tensor_pow t A) '' s) (T.approx_tensor_pow t S) := by
  refine ⟨T.shift_mem_closed t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (shift_le_shift_iff_closed t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.shift_mem_closed (-t) B hB
    have e : T.approx_tensor_pow t (T.approx_tensor_pow (-t) B) = B := by rw [← shift_add_closed _ _ hB, add_neg_cancel, shift_zero_closed hB]
    rw [← e, shift_le_shift_iff_closed t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (shift_le_shift_iff_closed t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem base_lattice_mem_C : T.o ∈ T.C Unit := by simpa only [subspace_pow_unit_eq] using (base_pow_mem_closed : T.o.pow Unit ∈ T.C Unit)
private theorem origin_mem_unit_lattice : T.o ∈ T.L Unit := by simpa only [subspace_pow_unit_eq] using T.base_pow_mem_lattice Unit
private theorem defect_base_pow_eq_zero : T.toShiftedLatticeSystem.integerMatrixDegreeDefect T.o = 0 := by simpa only [subspace_pow_unit_eq] using T.toShiftedLatticeSystem.defect_base_pow_eq_zero Unit

end ClosedSubspaceSystem

namespace SaturatedSubspaceEmbedding
variable {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T)

private theorem local_subspace_mem_closed (S : M.Sub Unit) : b.localSubspaceOrderHom S ∈ T.C Unit := (b.pure S).1.1
private theorem local_subspace_le_base (S : M.Sub Unit) : b.localSubspaceOrderHom S ≤ T.o := (b.pure S).1.2.1.trans_eq (ClosedSubspaceSystem.subspace_pow_unit_eq _)

def IsShiftedFiltrationSup (y : M.F) (n : T.Sub Unit) : Prop := T.IsClosedSup (Set.range fun β => T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem IsShiftedFiltrationSup.le (h : b.IsShiftedFiltrationSup y n) (β : ℝ) : T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem IsShiftedFiltrationSup.loc_step_zero_le_local_lub (h : b.IsShiftedFiltrationSup y n) : b.localSubspaceOrderHom (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, ClosedSubspaceSystem.shift_zero_closed (b.local_subspace_mem_closed _)] at this

theorem IsShiftedFiltrationSup.mono (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (b.local_subspace_mem_closed _) (b.local_subspace_mem_closed _)).2 (b.localSubspaceOrderHom.mono (le β))).trans (h'.le β)

theorem IsShiftedFiltrationSup.translateLevels (h : b.IsShiftedFiltrationSup y n) (c : ℝ) : b.IsShiftedFiltrationSup (y.translateLevels c) (T.approx_tensor_pow (-c) n) := by
  unfold IsShiftedFiltrationSup
  convert ClosedSubspaceSystem.approx_tensor_pow_preserves_lub (-c) (by rintro _ ⟨β, rfl⟩; exact T.shift_mem_closed _ _ (b.local_subspace_mem_closed _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.approx_tensor_pow (-(β + c)) (b.localSubspaceOrderHom (y.step (β + c - c))) = T.approx_tensor_pow (-c) (T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β)))
  rw [add_sub_cancel_right, ← ClosedSubspaceSystem.shift_add_closed _ _ (b.local_subspace_mem_closed _), neg_add_rev]

variable (hm : M.totalValuation = 1)
include hm

variable (b) in
/-- Every filtration admits a local supremum lattice in L whose degree equals its mean. -/
theorem exists_local_lub_and_degree_eq_mean (y : M.F) : ∃ n ∈ T.L Unit, b.IsShiftedFiltrationSup y n ∧ T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = y.slopeMoment := by
  have f : (fun β => T.endomorphismRank (b.localSubspaceOrderHom (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then Shukta.totalValuation (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.total_valuation_eq_total_mass, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, statusFlagWeight⟩ := ClosedSubspaceSystem.exists_lattice_closedSup_integral (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.localSubspaceOrderHom.mono (y.anti h)) (by rw [f]; exact y.integrable_val_step_sub_strict_baseline)
  exact ⟨n, hn, hj, by rw [statusFlagWeight, f, ← ValuedFiltration.slope_moment_eq_integral_strict_center]⟩


theorem IsShiftedFiltrationSup.stepBoxUnion_mem_sublattice (h : b.IsShiftedFiltrationSup y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := exists_local_lub_and_degree_eq_mean b hm y; rwa [ClosedSubspaceSystem.IsClosedSup.eq_of_same_limit_data h h']

theorem IsShiftedFiltrationSup.integerMatrixDegreeDefect (h : b.IsShiftedFiltrationSup y n) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = y.slopeMoment := by
  obtain ⟨n', -, h', statusFlagWeight⟩ := exists_local_lub_and_degree_eq_mean b hm y; rwa [ClosedSubspaceSystem.IsClosedSup.eq_of_same_limit_data h h']

theorem IsShiftedFiltrationSup.local_lub_sup_zero (h : b.IsShiftedFiltrationSup y n) : b.IsShiftedFiltrationSup (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.approx_tensor_pow (-β) (b.localSubspaceOrderHom ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.approx_tensor_pow (-β) T.o else T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β)) := fun β => by
    rw [ValuedFiltration.step_sup_filtrations, ValuedFiltration.zero_filtration_step]; split_ifs <;> simp [b.local_subspace_map_top hm, ClosedSubspaceSystem.subspace_pow_unit_eq]
  refine ⟨(T.C Unit).sup_mem h.1 ClosedSubspaceSystem.base_lattice_mem_C, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.shift_le_self_of_nonneg _ (by linarith) _ ClosedSubspaceSystem.base_lattice_mem_C).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (b.local_subspace_mem_closed _) ClosedSubspaceSystem.base_lattice_mem_C).2 (b.local_subspace_le_base _)).trans this, this]
  · simpa [ClosedSubspaceSystem.shift_zero_closed ClosedSubspaceSystem.base_lattice_mem_C] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem IsShiftedFiltrationSup.degree_inf_o_eq_inf_zero_mean (h : b.IsShiftedFiltrationSup y n) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n ⊓ T.o) = (y ⊓ 0).slopeMoment := by
  have e := ClosedSubspaceSystem.defect_sup_add_inf (h.stepBoxUnion_mem_sublattice hm) ClosedSubspaceSystem.origin_mem_unit_lattice
  have := ValuedFiltration.filtration_mean_modular y 0
  rw [(h.local_lub_sup_zero hm).integerMatrixDegreeDefect hm, h.integerMatrixDegreeDefect hm, ClosedSubspaceSystem.defect_base_pow_eq_zero] at e; rw [ValuedFiltration.slope_moment_zero] at this; linarith

theorem IsShiftedFiltrationSup.meet_closed (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n') (e : (y ⊔ y').slopeMoment ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n ⊔ n')) :
    b.IsShiftedFiltrationSup (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, hInfLubMemL, hj, statusFlagWeight⟩ := exists_local_lub_and_degree_eq_mean b hm (y ⊓ y')
  have mod := ClosedSubspaceSystem.defect_sup_add_inf (h.stepBoxUnion_mem_sublattice hm) (h'.stepBoxUnion_mem_sublattice hm)
  have := ValuedFiltration.filtration_mean_modular y y'
  rw [h.integerMatrixDegreeDefect hm, h'.integerMatrixDegreeDefect hm] at mod
  rwa [← ClosedSubspaceSystem.eq_of_le_of_defect_le_closed hInfLubMemL ((T.L Unit).inf_mem (h.stepBoxUnion_mem_sublattice hm) (h'.stepBoxUnion_mem_sublattice hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [statusFlagWeight]; linarith)]

theorem IsShiftedFiltrationSup.loc_step_zero_sup_le_inf_o_sup (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n')
    (e : (y ⊔ y').slopeMoment ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n ⊔ n')) : b.localSubspaceOrderHom (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := exists_local_lub_and_degree_eq_mean b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx ClosedSubspaceSystem.origin_mem_unit_lattice
  have m1 := ClosedSubspaceSystem.defect_sup_add_inf (ho (h.stepBoxUnion_mem_sublattice hm)) (ho (h'.stepBoxUnion_mem_sublattice hm))
  rw [inf_inf_inf_comm, inf_idem, (h.meet_closed hm h' e).degree_inf_o_eq_inf_zero_mean hm, h.degree_inf_o_eq_inf_zero_mean hm, h'.degree_inf_o_eq_inf_zero_mean hm] at m1
  have hAuxiliaryIdentity := ValuedFiltration.filtration_mean_modular (y ⊓ 0) (y' ⊓ 0)
  rw [← ValuedFiltration.filtration_sup_inf_zero_distrib, inf_inf_inf_comm, inf_idem] at hAuxiliaryIdentity
  rw [ClosedSubspaceSystem.eq_of_le_of_defect_le_closed ((T.L Unit).sup_mem (ho (h.stepBoxUnion_mem_sublattice hm)) (ho (h'.stepBoxUnion_mem_sublattice hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.degree_inf_o_eq_inf_zero_mean hm]; linarith), ← ValuedFiltration.step_sup_filtrations]
  exact le_inf hj.loc_step_zero_le_local_lub (b.local_subspace_le_base _)
end SaturatedSubspaceEmbedding

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ShuktaConstructionData

private theorem global_pairInput_eq_sup_shift_mean (Z : ShuktaConstructionData) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (β β' : ℝ) :
    Z.J (FiltrationMatrixInput.pairInput x β x' β') = ((Z.F x).translateLevels β ⊔ (Z.F x').translateLevels β').slopeMoment := by
  have statusFlagWeight : HasStdBasisCols (FiltrationMatrixInput.pairInput x β x' β').v := fun _ => ⟨false, fun _ => by simp [FiltrationMatrixInput.pairInput]⟩
  rw [← Z.rep.deg _ (FiltrationMatrixInput.pairInput_valid hx hx' β β'), integralDegreeFunctional_eq_degree, matrixFiltrationDegree_eq_shifted_zero Z.rep.mass statusFlagWeight,
    matrixFiltrationDegree_eq_mean Z.rep.mass statusFlagWeight]
  congr 1 with b
  simp [matrixFiltrationObj_step, matrixSpanSubspace, iSup_bool_eq, FiltrationMatrixInput.pairInput, SubspaceSystem.Sub.boxDefect_unit_one_eq_self, sup_comm]

namespace PrimeLocalData
variable {Z : ShuktaConstructionData} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)
include hℓ

private theorem unitSubspace_is_local_lub {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) : D.localizationMorphism.IsShiftedFiltrationSup (Z.F x) (D.R.U x) := by
  simpa only [SaturatedSubspaceEmbedding.IsShiftedFiltrationSup, D.loc_step_eq_limit x _ hx] using
    D.R.unitSubspace_is_sup_shifted_limitStep isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hx

private theorem eval_sup_shift_eq {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (β β' : ℝ) :
    D.R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (D.R.T.approx_tensor_pow (-β) (D.R.U x) ⊔ D.R.T.approx_tensor_pow (-β') (D.R.U x')) =
      ((Z.F x).translateLevels β ⊔ (Z.F x').translateLevels β').slopeMoment := by
  rw [← global_pairInput_eq_sup_shift_mean Z hx hx', Z.model.densitySubgraph.degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hx hx', ← Z.pair_val_eq_shift_add_excess_integral hℓ D.R hx hx',
    ← (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hx hx', ← D.R.value _ (FiltrationMatrixInput.pairInput_valid hx hx' β β'),
    SubspaceSystem.Sub.matrixSup_bool_eq_sup]
  simp [FiltrationMatrixInput.pairInput, SubspaceSystem.Sub.boxDefect_unit_one_eq_self]

private theorem loc_step_sup_le_approxStep_sup {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (b b' t : ℝ) :
    D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.approxStep x b t ⊔ D.R.approxStep x' b' t := by
  obtain ⟨ξ, hXiValueCondition⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hXiValueCondition]
    positivity
  have step_eq : ∀ {z : IndexedPartitionFiltration RichIndex}, z.HasFiniteFiltrationSupport → ∀ c,
      (Z.F (z.scaleFiltration (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← hXiValueCondition, Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model hz hξ, ValuedFiltration.smul_filtration_step hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := isAdmissibleClass_finiteSupport.scale hx (Real.exp_pos t)
  have hX' := isAdmissibleClass_finiteSupport.scale hx' (Real.exp_pos t)
  have h := ((unitSubspace_is_local_lub hℓ D hX).translateLevels (-(Real.exp t * b))).loc_step_zero_sup_le_inf_o_sup Z.rep.mass
    ((unitSubspace_is_local_lub hℓ D hX').translateLevels (-(Real.exp t * b'))) (eval_sup_shift_eq hℓ D hX hX' _ _).ge
  simp only [ValuedFiltration.step_translate_levels, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem approxStep_local_conv_limitStep {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (b φ : ℝ) :
    D.R.T.toRelativeRankSubspaceSystem.IsReductionCompatible atTop (D.R.approxStep x b) fun _ => D.R.T.truncateAtLevel φ (D.R.upperRayWithBot x b) := by
  exact (ClosedSubspaceSystem.closedInf_spec_antitone_curve (fun t => (D.R.T.C Unit).inf_mem
      (ClosedSubspaceSystem.subspace_pow_unit_eq D.R.T.o ▸ ClosedSubspaceSystem.base_pow_mem_closed)
      (D.R.T.shift_mem_closed _ _ (D.R.mem _ (isAdmissibleClass_finiteSupport.scale hx (Real.exp_pos t)))))
    (D.R.approxStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand
    (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hx b)).2 φ

/-- The prime localization morphism preserves binary joins of filtration steps exactly. -/
theorem loc_step_sup_exact {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (b b' : ℝ) :
    D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b) ⊔ D.localizationMorphism.localSubspaceOrderHom ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.localizationMorphism.localSubspaceOrderHom.monotone.le_map_sup _ _)
  rw [D.loc_step_eq_limit x b hx, D.loc_step_eq_limit x' b' hx']
  have hPairingEstimate : ∀ {z : IndexedPartitionFiltration RichIndex}, z.HasFiniteFiltrationSupport → ∀ c, D.R.upperRayWithBot z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hz c).1.1
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (D.localizationMorphism.pure _).1.1 ((D.R.T.C Unit).sup_mem (hPairingEstimate hx b) (hPairingEstimate hx' b'))
    fun φ => CompleteRelativeRankSystem.closed_superlevel_of_degree_usc D.R.T.toCompleteRelativeRankSystem (l := atTop)
      (((approxStep_local_conv_limitStep hℓ D hx b φ).join_closed (approxStep_local_conv_limitStep hℓ D hx' b' φ)).mono
    (.of_forall (loc_step_sup_le_approxStep_sup hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

/-- Prime-local ranks of integer matrix combinations of limiting steps are power invariant. -/
theorem prime_local_rank_power_invariant {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    D.R.T.endomorphismRank (SubspaceSystem.Sub.matrixSupSubspace v fun i => D.R.upperRayWithBot (c.pow (x i)) (a i)) =
      D.R.T.endomorphismRank (SubspaceSystem.Sub.matrixSupSubspace v fun i => D.R.upperRayWithBot (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → IndexedPartitionFiltration RichIndex :=
      fun o => o.elim IndexedPartitionFiltration.inducedConstruction fun i => IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i))
  let x₁ : Option κ → IndexedPartitionFiltration RichIndex := fun o => o.elim IndexedPartitionFiltration.inducedConstruction fun i => c.pow (x i)
  have key := D.R.local_shift_homog_of_val_homog isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand
    (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) x₀ x₁ (fun o => o.rec isAdmissibleClass_finiteSupport.zero fun i => (c.hasFiniteSupport_replication_pow (h i)).2)
    (fun o => o.rec isAdmissibleClass_finiteSupport.zero fun i => (c.hasFiniteSupport_replication_pow (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → IndexedPartitionFiltration RichIndex := fun i j => ((a' i).elim IndexedPartitionFiltration.inducedConstruction fun k => x k j).scaleFiltration (ξ i)
  have hy : ∀ i j, (y i j).IsSupportedFiltration (c.I j) := fun i j => by
    refine .scaleFiltration ?_ (hξ i)
    cases a' i
    exacts [IndexedPartitionFiltration.isSupported_zeroFiltration, h _ j]
  have e : ∀ i, (x₁ (a' i)).scaleFiltration (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).scaleFiltration (ξ i) = IndexedPartitionFiltration.listAddFiltration (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, IndexedPartitionFiltration.zeroFiltration_scale_eq (hξ i), c.replication_pow_zero, c.replication_pow_scale_comm (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.power_inv_prime_delta ℓ hℓ c v' y β hv' hy
end PrimeLocalData
end ShuktaConstructionData

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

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

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

namespace ValuedFiltration
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

/-- Predicate that an order hom preserves all pairwise step-intersection ranks between two filtrations. -/
def PreservesPairInfRank (x y : ValuedFiltration L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem PreservesPairInfRank.dist_eq_scaled_dist {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) :
    dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y := by
  have e : jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y :=
    joint_slope_measure_eq_of_rectangle _ _ fun a b => by
      rw [joint_slope_real_Ici_prod_Ici]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [ValuedFiltration.dist_sq_eq_slope_difference_moment, ValuedFiltration.dist_sq_eq_slope_difference_moment, e])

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

variable {A} {N : RankedSubspaceSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) N} (h : A.FilteredReductionHom N f b)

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
