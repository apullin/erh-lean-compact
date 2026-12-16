module

public import DigitFiltration.Windows.OverlapPairings
import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Profiles.CombinationCores

/-! Approximates supported digit weights by generated towers and identifies limit tower pairings through logarithmic weight products. -/

section
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.WindowFiltrationLimits
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n j j' : ℕ}
inductive DigitFiltrationRelations (D : SingleDigitFiltrationSystem W) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jetFiber {η l : ℝ} (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) {j : ℕ}
      (hj : j ≤ n) : DigitFiltrationRelations D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : DigitFiltrationRelations D E (kernelPartitionFiltration W E) (kernelPartitionFiltration W E)
structure GradedSubspaceFamily (D : SingleDigitFiltrationSystem W) (γ : ℝ → ℝ≥0) (X : ∀ j, PrimePowerFiltration W j) : Prop where
  filtrationEntropyProfile : IsDigitWeight p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : DigitSampleSpace → ZMod (p ^ n)⦄, IsLocallyUniform E →
    Span (DigitFiltrationRelations D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → X j (fun ω ↦ β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    WeightedDigitAssembly.IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : SingleDigitFiltrationSystem W} [W.IsDense] {E : DigitSampleSpace → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0}
  {X X' : ∀ j, PrimePowerFiltration W j}
omit [W.IsDense] in
theorem prime_power_lift_self (x : PrimePowerFiltration W j) : x.up j = x :=
  funext fun E ↦ congrArg x (funext fun ω ↦ zmod_truncate_same_exponent (E ω))
theorem partition_pairing_prefix_eq_level_mass (hp : 7 ≤ p) (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (hj : j ≤ n) :
    conePairing (kernelPartitionFiltration W E) (low D n γ j E) = j * digitWeightMass p γ := by
  have top : kernelPartitionFiltration W E = low D n (fun _ ↦ 1) n E := by
    rw [← weighted_digits_one_eq_full (D := D) hE, low]
    exact WeightedDigitAssembly.weighted_digits_eq_of_eq_on_interval (fun i hi ↦ by unfold prefixDigitWeights
                                                                                    aesop) E
  rw [top, inner_prod_map_shift_eq_sub hp hE (IsDigitWeight.const 1) h le_rfl, min_eq_right hj]
  simp [digitWeightPairing, digitWeightMass]
private theorem prefix_weighted_filtration_zero (hE : IsLocallyUniform E) : low D n 0 j E = 0 := by
  rw [low, show prefixDigitWeights (0 : ℝ → ℝ≥0) j = 0 from funext fun i ↦ by simp [prefixDigitWeights]]
  exact WeightedDigitAssembly.weighted_digit_filtration_zero hE
private theorem prefix_weighted_filtration_smul (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (c : ℝ≥0) :
    low D n (c • γ) j E = c • low D n γ j E := by
  unfold low
  rw [← WeightedDigitAssembly.weighted_digit_filtration_smul hE (is_digit_weight_prefix_digit_weights h j)]
  exact congrArg (weightedDigitFiltration D n · E) (funext fun i ↦ by simp [prefixDigitWeights])
private theorem prefix_weighted_filtration_add (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (weighted_digits_add_smul_pairing (is_digit_weight_prefix_digit_weights h j) (is_digit_weight_prefix_digit_weights h' j) 1 hE).1]
  exact congrArg (weightedDigitFiltration D n · E) (funext fun i ↦ by by_cases hi : i < j <;> simp [prefixDigitWeights, hi])
variable (D) in
theorem exists_compatible_span_frame (hp : 7 ≤ p) (hE : IsLocallyUniform E) :
    ∃ oppositeFiltration, HasCompatibleSpanGenerators (truncationSumFiltration W n E) oppositeFiltration (WeightedDigitAssembly.weightedDigitFiltrationSet D E) (DigitFiltrationRelations D E) := by
  obtain ⟨oppositeFiltration, opposite_pairs, pairwise_split⟩ := exists_extension_with_compatible_pair D hE
  have mass : ∀ {η l : ℝ} (h : FlatLocus p η l) (L : IsFiniteStepPresentation D η l) {j : ℕ}, j ≤ n →
      conePairing (low D n (windowIndicator η l) j E) (kernelPartitionFiltration W E) ≤ conePairing ((L.G j).up n E) (kernelPartitionFiltration W E) := by
    intro η l h L j hj
    rw [cone_pairing_comm, cone_pairing_comm _ (kernelPartitionFiltration W E), partition_pairing_prefix_eq_level_mass hp hE (isDigitWeight_windowIndicator _ _) hj, digitWeightMass, h.integrals_window_indicator_moments.1,
      ((L.good _).up_filtration_properties h hj).2.2.2.2.1 E hE]
  refine ⟨oppositeFiltration, opposite_pairs, WeightedDigitAssembly.weighted_digit_filtration_set_flat hE, pairwise_split, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_,
    fun x y x' y' hxy hxy' ↦ ?_⟩
  · cases hxy
    exacts [lower_bound_mem_closed (isDigitWeight_windowIndicator _ _) _, ⟨_, fun _ ↦ IsDigitWeight.const 1, (weighted_digits_one_eq_full hE).symm⟩]
  · cases hxy with | jetFiber h _ L hj => exact lifted_window_ray_equiv_prefix h L hj hE | top => exact IsReductionCompatible.reductionChain_refl _ _
  · cases hxy with
    | jetFiber h hI L hj =>
      cases hxy' with
      | jetFiber h' hI' L' hj' => rw [inner_prod_map_shift_eq_sub hp hE (isDigitWeight_windowIndicator _ _) (isDigitWeight_windowIndicator _ _) hj,
          lifted_window_pairing_eq_overlap h h' hI hI' L L' hj hj' hE]
      | top => simp_all
    | top =>
      cases hxy' with
      | jetFiber h' hI' L' hj' => rw [cone_pairing_comm, cone_pairing_comm (kernelPartitionFiltration W E)]
                                  simp_all
      | top => simp

namespace GradedSubspaceFamily
variable (hp : 7 ≤ p) (F : GradedSubspaceFamily D γ X)
include hp F
theorem tendsto_of_approximation (hj : j ≤ n) (hE : IsLocallyUniform E) : IsReductionCompatible (truncationSumFiltration W n E) ((X j).up n E) (low D n γ j E) :=
  (exists_compatible_span_frame D hp hE).choose_spec.ray_equiv_of_span (F.span hj hE)
theorem cone_pairing_eq_joint_moment (F' : GradedSubspaceFamily D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    conePairing ((X j).up n E) ((X' j').up n E) = conePairing (low D n γ j E) (low D n γ' j' E) :=
  (exists_compatible_span_frame D hp hE).choose_spec.span_preserves_cone_pairing (F.span hj hE) (F'.span hj' hE)
theorem totalValuation (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (kernelPartitionFiltration W E) ((X j).up n E) = conePairing (kernelPartitionFiltration W E) (low D n γ j E) :=
  (exists_compatible_span_frame D hp hE).choose_spec.span_preserves_cone_pairing (.gen .top) (F.span hj hE)
theorem dist_eq_scaled_dist (F' : GradedSubspaceFamily D γ' X') (hj : j ≤ n) (hE : IsLocallyUniform E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, ← cone_pairing_self, ← cone_pairing_self, F.cone_pairing_eq_joint_moment hp F hj hj hE,
    F'.cone_pairing_eq_joint_moment hp F' hj hj hE, F.cone_pairing_eq_joint_moment hp F' hj hj hE]
end GradedSubspaceFamily
theorem nonpositive_of_ray_equiv_weighted (hp : 7 ≤ p) (hE : IsLocallyUniform E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsDigitWeight p (δ i))
    {x : W.M.F} (h : IsReductionCompatible (truncationSumFiltration W n E) x (weightedDigitFiltration D n δ E)) : IsNonpositiveOnFixedPoints x := by
  simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) hδ h).1 0
theorem GradedSubspaceFamily.is_equivariant_replication_family (hp : 7 ≤ p) (F : GradedSubspaceFamily D γ X) (hj : j ≤ n) : IsEquivariantReplicationFamily ((X j).up n) := by
  refine PrimePowerLiftAssembly.lift_prime_power_equivariant hj ⟨F.eqv j, fun E hE ↦ ?_⟩
  have := F.tendsto_of_approximation hp le_rfl hE
  rw [prime_power_lift_self] at this
  exact nonpositive_of_ray_equiv_weighted hp hE (is_digit_weight_prefix_digit_weights F.filtrationEntropyProfile j) this

theorem window_tower_is_generated {η l : ℝ} (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) :
    GradedSubspaceFamily D (windowIndicator η l) L.G where
  filtrationEntropyProfile := isDigitWeight_windowIndicator η l
  span _ _ hj _ _ := .gen (.jetFiber h hI L hj)
  eqv j := (L.good j).is_equivariant_replication_family.eqv
  unit j := (L.good j).unit
  sh _ _ _ i hj hj' hi := lifted_levels_shear_compatible h L i hj hj' hi
theorem zero_filtration_tower_generated : GradedSubspaceFamily D 0 fun _ _ ↦ 0 where
  filtrationEntropyProfile := WeightedDigitAssembly.isDigitWeight_zero
  span _ _ _ _ hE := by rw [prefix_weighted_filtration_zero hE]
                        exact .zero
  eqv _ g _ _ := digit_smul_zero g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem GradedSubspaceFamily.smul (F : GradedSubspaceFamily D γ X) (c : ℝ≥0) : GradedSubspaceFamily D (c • γ) fun j E ↦ c • X j E where
  filtrationEntropyProfile := F.filtrationEntropyProfile.smul c
  span _ _ hj _ hE := by rw [prefix_weighted_filtration_smul hE F.filtrationEntropyProfile]
                         exact (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
open WeightedDigitAssembly in
theorem graded_shift_box_eq_shift_add {κ : ZMod (p ^ n)} {x x' y y' : PrimePowerFiltration W n} (hx : IsEquivariantReplicationFamily x) (hx' : IsEquivariantReplicationFamily x')
    (hxx : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : IsPrimePowerShearCompatible κ x y) (s' : IsPrimePowerShearCompatible κ x' y') :
    IsPrimePowerShearCompatible κ (fun E ↦ x E ⊞₂ x' E) fun E ↦ y E ⊞₂ y' E := by
  intro E E' hE
  have swap : ∀ {L : DigitSampleSpace → ZMod (p ^ n)}, IsLocallyUniform (commonRefinement L E') →
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := fun hL ↦ by
    obtain ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 hL
    exact ((box_product_identities_of_indep ind (hx.replication_bound _ u) (hx'.replication_bound _ u) (hxx _ u) (hx.eqv.idempotent_fixes_image u) (hx'.eqv.idempotent_fixes_image u)
      (hy.idempotent_fixes_image u') (hy'.idempotent_fixes_image u')).2.2).symm
  rw [swap (joint_uniform_add_smul_fst_keep_snd hE κ), s E E' hE, s' E E' hE, swap hE]
theorem GradedSubspaceFamily.box (hp : 7 ≤ p) (F : GradedSubspaceFamily D γ X) (F' : GradedSubspaceFamily D γ' X') :
    GradedSubspaceFamily D (γ + γ') fun j E ↦ X j E ⊞₂ X' j E where
  filtrationEntropyProfile := F.filtrationEntropyProfile.add F'.filtrationEntropyProfile
  span _ _ hj _ hE := by rw [prefix_weighted_filtration_add hE F.filtrationEntropyProfile F'.filtrationEntropyProfile]
                         exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [smul_box_eq, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := graded_shift_box_eq_shift_add (F.is_equivariant_replication_family hp hj) (F'.is_equivariant_replication_family hp hj) (fun E hE ↦ by
      have tendsto_of_approximation := (exists_compatible_span_frame D hp hE).choose_spec.ray_equiv_of_span ((F.span hj hE).box (F'.span hj hE))
      rw [← prefix_weighted_filtration_add hE F.filtrationEntropyProfile F'.filtrationEntropyProfile] at tendsto_of_approximation
      exact nonpositive_of_ray_equiv_weighted hp hE (is_digit_weight_prefix_digit_weights (F.filtrationEntropyProfile.add F'.filtrationEntropyProfile) j) tendsto_of_approximation)
    (F.is_equivariant_replication_family hp hj').eqv (F'.is_equivariant_replication_family hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
variable (D) in
/-- Supported weights can be approximated in squared logarithmic distance by weights with generated filtration towers. -/
theorem exists_generated_tower_approx_weight (hp : 7 ≤ p) (h : IsSupportedDigitWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' X, GradedSubspaceFamily D γ' X ∧ digitWeightDistSq p γ γ' < ε := by
  obtain ⟨k, η, l, c, hw, hd⟩ := exists_window_sum_approx_digit_weight hp h hε
  have L i := (exists_filtration_representation (D := D) (hw i).1).some
  have sum : ∀ s : Finset (Fin k), ∃ X, GradedSubspaceFamily D (∑ i ∈ s, c i • windowIndicator (η i) (l i)) X := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, zero_filtration_tower_generated⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨_, ((window_tower_is_generated (hw a).1 (hw a).2 (L a)).smul (c a)).box hp ih.choose_spec⟩
  aesop
end Shukta.DigitFiltrationSynthesis.WindowFiltrationLimits
end
open Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.WindowFiltrationLimits
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n j j' : ℕ}
/-- Packages generated towers for approximating weights whose squared logarithmic distance from the target weight tends to zero. -/
structure DigitWeightTowerApproximation (D : SingleDigitFiltrationSystem W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, PrimePowerFiltration W j
  seven_le_prime : 7 ≤ p
  filtrationEntropyProfile : IsDigitWeight p γ
  reindexApproximation : ∀ k, GradedSubspaceFamily D (δ k) (X k)
  lim : Tendsto (fun k ↦ digitWeightDistSq p γ (δ k)) atTop (𝓝 0)
variable {D : SingleDigitFiltrationSystem W} {γ γ' : ℝ → ℝ≥0}
def DigitWeightTowerApproximation.Z (A : DigitWeightTowerApproximation D γ) j : PrimePowerFiltration W j := fun E ↦ limUnder atTop fun k ↦ A.X k j E
theorem relative_equiv_of_tendsto {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, IsReductionCompatible Ξ (x k) (y k)) : IsReductionCompatible Ξ a b := by
  simp [IsReductionCompatible] at h ⊢
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))) fun k ↦ ?_) (ray_dist_nonneg _ _ _)
  linarith [h k, ray_dist_triangle Ξ a (x k) b, ray_dist_triangle Ξ (x k) (y k) b, ray_dist_le_dist Ξ a (x k),
    ray_dist_le_dist Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCAT0Space Y] {a b : Y} {x y : ℕ → Y}
omit [CompleteCAT0Space Y] in
theorem ultralimit_extensionality (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k ↦ conePairing (x k) (y k)) atTop (𝓝 (conePairing a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendsto_box (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k ↦ x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ dist_box_le_sum_dist _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem nonempty_digit_weight_approximation (hp : 7 ≤ p) (h : IsSupportedDigitWeight p γ) : Nonempty (DigitWeightTowerApproximation D γ) := by
  choose δ X F lt using fun k : ℕ ↦ exists_generated_tower_approx_weight D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem relative_shift_dist_eq (hp : 7 ≤ p) {E} (hE : IsLocallyUniform E) (h : IsDigitWeight p γ)
    (h' : IsDigitWeight p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * digitWeightDistSq p γ γ' := by
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, inner_prod_map_shift_eq_sub hp hE h h hj, inner_prod_map_shift_eq_sub hp hE h' h' hj,
    inner_prod_map_shift_eq_sub hp hE h h' hj, digit_weight_dist_sq_eq_pairings h h', min_self]
  ring
namespace DigitWeightTowerApproximation
variable (A : DigitWeightTowerApproximation D γ) {E : DigitSampleSpace → ZMod (p ^ n)}
theorem tendsto_weighted_prefix_approx (hj : j ≤ n) (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * digitWeightDistSq p γ (A.δ k)) :=
    fun k ↦ by
      rw [dist_comm, ← relative_shift_dist_eq (D := D) A.seven_le_prime hE A.filtrationEntropyProfile (A.reindexApproximation k).filtrationEntropyProfile hj, Real.sqrt_sq dist_nonneg]
  simp [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_approximating_tower {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d := fun k k' ↦ by
    have e := (A.reindexApproximation k).dist_eq_scaled_dist A.seven_le_prime (A.reindexApproximation k') le_rfl hE
    rwa [prime_power_lift_self, prime_power_lift_self] at e
  have c := (A.tendsto_weighted_prefix_approx le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simp_all
theorem tendsto_lifted_approximating_tower (hj : j ≤ n) (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate hj))
theorem level_approx_pull_forward (hj : j ≤ n) (hE : IsLocallyUniform E) : IsReductionCompatible (truncationSumFiltration W n E) ((A.Z j).up n E) (low D n γ j E) :=
  relative_equiv_of_tendsto (A.tendsto_lifted_approximating_tower hj hE) (A.tendsto_weighted_prefix_approx hj hE) fun k ↦ (A.reindexApproximation k).tendsto_of_approximation A.seven_le_prime hj hE
theorem tendsto_of_approximation {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    IsReductionCompatible (truncationSumFiltration W j E) (A.Z j E) (weightedDigitFiltration D j (fun _ ↦ γ) E) := by
  have h := A.level_approx_pull_forward le_rfl hE
  rwa [prime_power_lift_self, low,
    WeightedDigitAssembly.weighted_digits_eq_of_eq_on_interval (γ' := fun _ ↦ γ) (fun i hi ↦ by grind [prefixDigitWeights]) E] at h
/-- Describes the pairing of lifted limit towers by the smaller level times the logarithmic weight pairing. -/
theorem limitTowerPairing (A' : DigitWeightTowerApproximation D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    conePairing ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * digitWeightPairing p γ γ' := by
  rw [← inner_prod_map_shift_eq_sub (D := D) A.seven_le_prime hE A.filtrationEntropyProfile A'.filtrationEntropyProfile hj]
  exact tendsto_nhds_unique (ultralimit_extensionality (A.tendsto_lifted_approximating_tower hj hE) (A'.tendsto_lifted_approximating_tower hj' hE)) <|
    (ultralimit_extensionality (A.tendsto_weighted_prefix_approx hj hE) (A'.tendsto_weighted_prefix_approx hj' hE)).congr fun k ↦
    ((A.reindexApproximation k).cone_pairing_eq_joint_moment A.seven_le_prime (A'.reindexApproximation k) hj hj' hE).symm
theorem totalValuation {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) : conePairing (kernelPartitionFiltration W E) (A.Z j E) = j * digitWeightMass p γ := by
  rw [← partition_pairing_prefix_eq_level_mass (D := D) A.seven_le_prime hE A.filtrationEntropyProfile le_rfl]
  refine tendsto_nhds_unique (ultralimit_extensionality tendsto_const_nhds (A.tendsto_approximating_tower hE)) ?_
  refine (ultralimit_extensionality tendsto_const_nhds (A.tendsto_weighted_prefix_approx le_rfl hE)).congr fun k ↦ ?_
  have e := (A.reindexApproximation k).totalValuation A.seven_le_prime le_rfl hE
  rw [prime_power_lift_self] at e
  simp_all
theorem inducedConstruction {E : DigitSampleSpace → ZMod (p ^ 0)} (hE : IsLocallyUniform E) : A.Z 0 E = 0 := by
  have h := A.limitTowerPairing A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [prime_power_lift_self, cone_pairing_self] at h
  simpa [radialNorm] using h
theorem is_equivariant_replication_family (j : ℕ) : IsEquivariantReplicationFamily (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.tendsto_approximating_tower hE))
    ((A.tendsto_approximating_tower (hE.renameDigits g)).congr fun k ↦ ((A.reindexApproximation k).eqv j g E hE).symm)
  replication_bound _ hE := nonpositive_of_ray_equiv_weighted A.seven_le_prime hE (fun _ ↦ A.filtrationEntropyProfile) (A.tendsto_of_approximation hE)
omit [W.IsDense] in
theorem toActionUnit (β : (ZMod (p ^ j))ˣ) {E} (hE : IsLocallyUniform E) :
    A.Z j (fun ω ↦ β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k ↦ (A.reindexApproximation k).unit j β E hE)
theorem shiftBy (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    WeightedDigitAssembly.IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE ↦ by
  obtain ⟨h₁, h₂, -⟩ := locally_uniform_pair_iff.1 hE
  exact tendsto_nhds_unique (tendsto_box (A.tendsto_lifted_approximating_tower hj ((locally_uniform_pair_iff.1 (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1)) (A.tendsto_lifted_approximating_tower hj' h₂))
    ((tendsto_box (A.tendsto_lifted_approximating_tower hj h₁) (A.tendsto_lifted_approximating_tower hj' h₂)).congr fun k ↦
      ((A.reindexApproximation k).sh n j j' i hj hj' hi E E' hE).symm)
/-- A generated tower for the target weight agrees with the limiting tower on locally uniform inputs. -/
theorem limit_tower_eq_generated {X} (F : GradedSubspaceFamily D γ X) {E} (hE : IsLocallyUniform E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.tendsto_approximating_tower hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.tendsto_weighted_prefix_approx le_rfl hE)).congr fun k ↦ ?_
  have e := (A.reindexApproximation k).dist_eq_scaled_dist A.seven_le_prime F le_rfl hE
  rw [prime_power_lift_self, prime_power_lift_self] at e
  simp_all
end DigitWeightTowerApproximation
end Shukta.DigitFiltrationSynthesis.WindowFiltrationLimits
end
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

structure FiltrationMatrixInput (D : SingleDigitFiltrationSystem W) where
  Z : (ℝ → ℝ≥0) → ∀ j, PrimePowerFiltration W j
  seven_le_prime : 7 ≤ p
  zero : ∀ γ E, IsSupportedDigitWeight p γ → IsLocallyUniform E → Z γ 0 E = 0
  is_equivariant_replication_family : ∀ γ j, IsSupportedDigitWeight p γ → IsEquivariantReplicationFamily (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, IsSupportedDigitWeight p γ → IsLocallyUniform E → Z γ j (fun ω ↦ β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), IsSupportedDigitWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    WeightedDigitAssembly.IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  tendsto_of_approximation : ∀ γ j E, IsSupportedDigitWeight p γ → IsLocallyUniform E → IsReductionCompatible (truncationSumFiltration W j E) (Z γ j E) (weightedDigitFiltration D j (fun _ ↦ γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, IsSupportedDigitWeight p γ → IsSupportedDigitWeight p γ' → j ≤ n → j' ≤ n → IsLocallyUniform E →
    conePairing ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * digitWeightPairing p γ γ'
  mass : ∀ γ j E, IsSupportedDigitWeight p γ → IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (Z γ j E) = j * digitWeightMass p γ
  link : ∀ η l, DigitFiltrations.FlatLocus p η l → truncateAtLevel η l ⊆ openDigitInterval p → ∀ (L : IsFiniteStepPresentation D η l) j E, IsLocallyUniform E →
    Z (windowIndicator η l) j E = L.G j E

abbrev FiltrationMatrixInput.G {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) γ n j := (S.Z γ j).up n

variable [W.IsDense] {D : SingleDigitFiltrationSystem W}

open WindowFiltrationLimits in
/-- A prime at least seven admits a filtration matrix input for the single digit system. -/
theorem exists_filtration_realization (D : SingleDigitFiltrationSystem W) (hp : 7 ≤ p) : Nonempty (FiltrationMatrixInput D) := by
  classical
  let A : ∀ γ, IsSupportedDigitWeight p γ → DigitWeightTowerApproximation D γ := fun γ h ↦ (nonempty_digit_weight_approximation D hp h).some
  exact ⟨{
    Z := fun γ j ↦ if h : IsSupportedDigitWeight p γ then (A γ h).Z j else fun _ ↦ 0
    seven_le_prime := hp
    zero := fun γ E h hE ↦ by simp [h]
                              exact (A γ h).inducedConstruction hE
    is_equivariant_replication_family := fun γ j h ↦ by simp [h]
                                                        exact (A γ h).is_equivariant_replication_family j
    unit := fun γ j β E h hE ↦ by simp [h]
                                  exact (A γ h).toActionUnit β hE
    sh := fun γ n j j' i h hj hj' hi ↦ by
      simp [h]
      exact (A γ h).shiftBy i hj hj' hi
    tendsto_of_approximation := fun γ j E h hE ↦ by simp [h]
                                                    exact (A γ h).tendsto_of_approximation hE
    gram := fun γ γ' n j j' E h h' hj hj' hE ↦ by
      simp only [h, h']
      exact (A γ h).limitTowerPairing (A γ' h') hj hj' hE
    mass := fun γ j E h hE ↦ by simp [h]
                                exact (A γ h).totalValuation hE
    link := fun η l hP hI L j E hE ↦ by
      simp [is_supported_digit_weight_window hI]
      exact (A _ (is_supported_digit_weight_window hI)).limit_tower_eq_generated (window_tower_is_generated hP hI L) hE }⟩

end Shukta.DigitFiltrationSynthesis
end
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone CompleteCAT0Space DigitFiltrations

section Modules
variable {p m : ℕ}













end Modules

inductive Cone {L : Type} [NormalizedCompleteValuedLattice L] (gen : Set (ValuedFiltration L)) : ValuedFiltration L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)


variable {p : ℕ} [Fact p.Prime]






variable [NeZero p] {W : PrimeFiberFilteredSystem p} {n : ℕ}



end Shukta.DigitFiltrationSynthesis
end
end
end
