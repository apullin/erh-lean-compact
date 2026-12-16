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

@[expose] public section
open scoped NNReal
open Filter Topology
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

inductive Cone {L : Type} [NormalizedCompleteValuedLattice L] (gen : Set (ValuedFiltration L)) : ValuedFiltration L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

variable [W.IsDense]
namespace WindowFiltrationLimits
open WeightedDigitAssembly
variable {n j j' : ℕ}
inductive DigitFiltrationRelations (D : SingleDigitFiltrationSystem W) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jetFiber {η l} (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) {j}
      (hj : j ≤ n) : DigitFiltrationRelations D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : DigitFiltrationRelations D E (kernelPartitionFiltration W E) (kernelPartitionFiltration W E)
structure GradedSubspaceFamily (D : SingleDigitFiltrationSystem W) (γ : ℝ → ℝ≥0) (X : ∀ j, PrimePowerFiltration W j) : Prop where
  filtrationEntropyProfile : IsDigitWeight p γ
  span : ∀ ⦃n j⦄ ⦃E : DigitSampleSpace → ZMod (p ^ n)⦄, j ≤ n → IsLocallyUniform E → Span (DigitFiltrationRelations D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → X j (β * E ·) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i → IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : SingleDigitFiltrationSystem W} {E : DigitSampleSpace → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, PrimePowerFiltration W j}
theorem prime_power_lift_self (x : PrimePowerFiltration W j) : x.up j = x :=
  funext fun E ↦ congrArg x (funext fun ω ↦ zmod_truncate_same_exponent (E ω))
theorem prefix_weighted_filtration_add (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (weighted_digits_add_smul_pairing (is_digit_weight_prefix_digit_weights h j) (is_digit_weight_prefix_digit_weights h' j) 1 hE).1]
  congr 1
  funext i
  by_cases hi : i < j <;> simp [prefixDigitWeights, hi]
theorem window_tower_is_generated {η l} (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) :
    GradedSubspaceFamily D (windowIndicator η l) L.G :=
  ⟨isDigitWeight_windowIndicator η l, fun _ _ _ hj _ ↦ .gen (.jetFiber h hI L hj), fun j ↦ (L.good j).is_equivariant_replication_family.eqv, fun j ↦ (L.good j).unit,
    fun _ _ _ i ↦ lifted_levels_shear_compatible h L i⟩
theorem zero_filtration_tower_generated : GradedSubspaceFamily D 0 0 where
  filtrationEntropyProfile := isDigitWeight_zero
  span _ _ _ _ hE := by
    rw [low, show prefixDigitWeights (0 : ℝ → ℝ≥0) _ = 0 from funext fun i ↦ ite_self _, weighted_digit_filtration_zero hE]
    exact .zero
  eqv _ g _ _ := digit_smul_zero g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem GradedSubspaceFamily.smul (F : GradedSubspaceFamily D γ X) (c : ℝ≥0) : GradedSubspaceFamily D (c • γ) fun j E ↦ c • X j E where
  filtrationEntropyProfile := F.filtrationEntropyProfile.smul c
  span _ _ _ hj hE := by
    convert (F.span hj hE).smul c using 1
    unfold low
    rw [← weighted_digit_filtration_smul hE (is_digit_weight_prefix_digit_weights F.filtrationEntropyProfile _)]
    congr 1
    funext i
    simp [prefixDigitWeights]
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem graded_shift_box_eq_shift_add {κ : ZMod (p ^ n)} {x x' y y' : PrimePowerFiltration W n} (hx : IsEquivariantReplicationFamily x) (hx' : IsEquivariantReplicationFamily x')
    (hxx : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : IsPrimePowerShearCompatible κ x y) (s' : IsPrimePowerShearCompatible κ x' y') :
    IsPrimePowerShearCompatible κ (fun E ↦ x E ⊞₂ x' E) fun E ↦ y E ⊞₂ y' E := by
  intro E E' hE
  have swap {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform (commonRefinement L E')) :
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := by
    obtain ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 hL
    exact ((box_product_identities_of_indep ind (hx.replication_bound _ u) (hx'.replication_bound _ u) (hxx _ u) (hx.eqv.idempotent_fixes_image u) (hx'.eqv.idempotent_fixes_image u)
      (hy.idempotent_fixes_image u') (hy'.idempotent_fixes_image u')).2.2).symm
  rw [swap (joint_uniform_add_smul_fst_keep_snd hE κ), s E E' hE, s' E E' hE, swap hE]
section
variable (hp : 7 ≤ p)
include hp
theorem partition_pairing_prefix_eq_level_mass (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (hj : j ≤ n) :
    conePairing (kernelPartitionFiltration W E) (low D n γ j E) = j * digitWeightMass p γ := by
  rw [show kernelPartitionFiltration W E = low D n (fun _ ↦ 1) n E from (weighted_digits_one_eq_full hE).symm.trans
    (weighted_digits_eq_of_eq_on_interval (fun i hi ↦ (if_pos hi).symm) E), inner_prod_map_shift_eq_sub hp hE (IsDigitWeight.const 1) h le_rfl, min_eq_right hj]
  simp [digitWeightPairing, digitWeightMass]
theorem exists_compatible_span_frame (hE : IsLocallyUniform E) :
    HasCompatibleSpanGenerators (truncationSumFiltration W n E) (exists_extension_with_compatible_pair D hE).choose (weightedDigitFiltrationSet D E) (DigitFiltrationRelations D E) := by
  have ⟨ho, hs⟩ := (exists_extension_with_compatible_pair D hE).choose_spec
  refine ⟨ho, weighted_digit_filtration_set_flat hE, hs, fun x y h ↦ ?_, fun x y h ↦ ?_, fun x y x' y' h h' ↦ ?_⟩
  · cases h
    exacts [lower_bound_mem_closed (isDigitWeight_windowIndicator _ _) _, ⟨_, fun _ ↦ IsDigitWeight.const 1, (weighted_digits_one_eq_full hE).symm⟩]
  · rcases h with ⟨h, -, L, hj⟩ | _
    exacts [lifted_window_ray_equiv_prefix h L hj hE, .reductionChain_refl _ _]
  have mass {η l} (h : FlatLocus p η l) (L : IsFiniteStepPresentation D η l) {j} (hj : j ≤ n) :
      conePairing (kernelPartitionFiltration W E) (low D n (windowIndicator η l) j E) ≤ conePairing (kernelPartitionFiltration W E) ((L.G j).up n E) := by
    rw [partition_pairing_prefix_eq_level_mass hp hE (isDigitWeight_windowIndicator _ _) hj, digitWeightMass, h.integrals_window_indicator_moments.1,
      ((L.good _).up_filtration_properties h hj).2.2.2.2.1 E hE]
  rcases h with ⟨h, hI, L, hj⟩ | _ <;> rcases h' with ⟨h', hI', L', hj'⟩ | _
  · rw [inner_prod_map_shift_eq_sub hp hE (isDigitWeight_windowIndicator _ _) (isDigitWeight_windowIndicator _ _) hj,
      lifted_window_pairing_eq_overlap h h' hI hI' L L' hj hj' hE]
  · simpa [cone_pairing_comm] using mass h L hj
  · exact mass h' L' hj'
  · simp

theorem GradedSubspaceFamily.dist_eq_scaled_dist (F : GradedSubspaceFamily D γ X) (F' : GradedSubspaceFamily D γ' X') {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    dist (X j E) (X' j E) = dist (low D j γ j E) (low D j γ' j E) := by
  have G := exists_compatible_span_frame (D := D) hp hE
  have s := F.span le_rfl hE
  have s' := F'.span le_rfl hE
  rw [← prime_power_lift_self (X j), ← prime_power_lift_self (X' j), ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, G.span_preserves_cone_pairing s s, G.span_preserves_cone_pairing s' s', G.span_preserves_cone_pairing s s']
theorem GradedSubspaceFamily.is_equivariant_replication_family (F : GradedSubspaceFamily D γ X) (hj : j ≤ n) : IsEquivariantReplicationFamily ((X j).up n) := by
  refine PrimePowerLiftAssembly.lift_prime_power_equivariant hj ⟨F.eqv j, fun E hE ↦ ?_⟩
  rw [← prime_power_lift_self (X j)]
  simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) (is_digit_weight_prefix_digit_weights F.filtrationEntropyProfile j)
    ((exists_compatible_span_frame hp hE).ray_equiv_of_span (F.span le_rfl hE))).1 0

theorem GradedSubspaceFamily.box (F : GradedSubspaceFamily D γ X) (F' : GradedSubspaceFamily D γ' X') :
    GradedSubspaceFamily D (γ + γ') fun j E ↦ X j E ⊞₂ X' j E where
  filtrationEntropyProfile := F.filtrationEntropyProfile.add F'.filtrationEntropyProfile
  span _ _ _ hj hE := by
    rw [prefix_weighted_filtration_add hE F.filtrationEntropyProfile F'.filtrationEntropyProfile]
    exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [smul_box_eq, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := graded_shift_box_eq_shift_add (F.is_equivariant_replication_family hp hj) (F'.is_equivariant_replication_family hp hj) (fun E hE ↦ by
      have := (exists_compatible_span_frame hp hE).ray_equiv_of_span ((F.span hj hE).box (F'.span hj hE))
      rw [← prefix_weighted_filtration_add hE F.filtrationEntropyProfile F'.filtrationEntropyProfile] at this
      simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) (is_digit_weight_prefix_digit_weights (F.filtrationEntropyProfile.add F'.filtrationEntropyProfile) j) this).1 0)
    (F.is_equivariant_replication_family hp hj').eqv (F'.is_equivariant_replication_family hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
end
/-- Packages generated towers for approximating weights whose squared logarithmic distance from the target weight tends to zero. -/
structure DigitWeightTowerApproximation (D : SingleDigitFiltrationSystem W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, PrimePowerFiltration W j
  seven_le_prime : 7 ≤ p
  filtrationEntropyProfile : IsDigitWeight p γ
  reindexApproximation : ∀ k, GradedSubspaceFamily D (δ k) (X k)
  lim : Tendsto (fun k ↦ digitWeightDistSq p γ (δ k)) atTop (𝓝 0)
def DigitWeightTowerApproximation.Z (A : DigitWeightTowerApproximation D γ) j : PrimePowerFiltration W j := fun E ↦ limUnder atTop fun k ↦ A.X k j E
theorem ultralimit_extensionality {a b} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k ↦ conePairing (x k) (y k)) atTop (𝓝 (conePairing a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub ((hx.dist hy).pow 2)).div_const 2
theorem relative_equiv_of_tendsto {Ξ a b} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, IsReductionCompatible Ξ (x k) (y k)) : IsReductionCompatible Ξ a b := by
  unfold IsReductionCompatible at *
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))) fun k ↦ ?_) (ray_dist_nonneg _ _ _)
  linarith [h k, ray_dist_triangle Ξ a (x k) b, ray_dist_triangle Ξ (x k) (y k) b, ray_dist_le_dist Ξ a (x k),
    ray_dist_le_dist Ξ (y k) b]
namespace DigitWeightTowerApproximation
variable (A : DigitWeightTowerApproximation D γ) {E : DigitSampleSpace → ZMod (p ^ n)}
theorem tendsto_weighted_prefix_approx (hj : j ≤ n) (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e k : dist (low D n (A.δ k) j E) (low D n γ j E) = √(j * digitWeightDistSq p γ (A.δ k)) := by
    have h := A.filtrationEntropyProfile
    have h' := (A.reindexApproximation k).filtrationEntropyProfile
    have hp := A.seven_le_prime
    rw [dist_comm, ← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, inner_prod_map_shift_eq_sub hp hE h h hj,
      inner_prod_map_shift_eq_sub hp hE h' h' hj, inner_prod_map_shift_eq_sub hp hE h h' hj, digit_weight_dist_sq_eq_pairings h h', min_self]
    ring_nf
  simpa [e] using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_approximating_tower {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ A.X k j E) atTop (𝓝 (A.Z j E)) := by
  have d := fun k k' ↦ (A.reindexApproximation k).dist_eq_scaled_dist A.seven_le_prime (A.reindexApproximation k') hE
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 (by simpa [d] using Metric.cauchySeq_iff.1 (A.tendsto_weighted_prefix_approx le_rfl hE).cauchySeq)))
theorem tendsto_of_approximation {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    IsReductionCompatible (truncationSumFiltration W j E) (A.Z j E) (weightedDigitFiltration D j (fun _ ↦ γ) E) := by
  rw [← prime_power_lift_self (A.Z j), ← weighted_digits_eq_of_eq_on_interval (γ := prefixDigitWeights γ j) (fun i hi ↦ if_pos hi) E]
  exact relative_equiv_of_tendsto (A.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate le_rfl))) (A.tendsto_weighted_prefix_approx le_rfl hE) fun k ↦
    (exists_compatible_span_frame A.seven_le_prime hE).ray_equiv_of_span ((A.reindexApproximation k).span le_rfl hE)
/-- Describes the pairing of lifted limit towers by the smaller level times the logarithmic weight pairing. -/
theorem limitTowerPairing (A' : DigitWeightTowerApproximation D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    conePairing ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * digitWeightPairing p γ γ' := by
  rw [← inner_prod_map_shift_eq_sub (D := D) A.seven_le_prime hE A.filtrationEntropyProfile A'.filtrationEntropyProfile hj]
  exact tendsto_nhds_unique (ultralimit_extensionality (A.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate hj))) (A'.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate hj')))) <|
    (ultralimit_extensionality (A.tendsto_weighted_prefix_approx hj hE) (A'.tendsto_weighted_prefix_approx hj' hE)).congr fun k ↦
    ((exists_compatible_span_frame A.seven_le_prime hE).span_preserves_cone_pairing ((A.reindexApproximation k).span hj hE) ((A'.reindexApproximation k).span hj' hE)).symm
end DigitWeightTowerApproximation
end WindowFiltrationLimits

open WindowFiltrationLimits in
/-- A prime at least seven admits a filtration matrix input for the single digit system. -/
theorem exists_filtration_realization (D : SingleDigitFiltrationSystem W) (hp : 7 ≤ p) : Nonempty (FiltrationMatrixInput D) := by
  classical
  have A γ (h : IsSupportedDigitWeight p γ) : DigitWeightTowerApproximation D γ := by
    choose K η l c hw hd using fun k : ℕ ↦ exists_window_sum_approx_digit_weight hp h (Nat.one_div_pos_of_nat (n := k))
    have sum k (s : Finset (Fin (K k))) : ∃ X, GradedSubspaceFamily D (∑ i ∈ s, c k i • windowIndicator (η k i) (l k i)) X := by
      refine s.induction_on ⟨_, zero_filtration_tower_generated⟩ fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha]
      exact ⟨_, ((window_tower_is_generated (hw k a).1 (hw k a).2 (exists_filtration_representation (hw k a).1).some).smul (c k a)).box hp ih.choose_spec⟩
    choose X F using fun k ↦ sum k .univ
    exact ⟨_, X, hp, h.1, F, squeeze_zero (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ (hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact ⟨fun γ j ↦ if h : IsSupportedDigitWeight p γ then (A γ h).Z j else 0, hp,
    fun γ E h hE ↦ by
      have := (A γ h).limitTowerPairing (A γ h) le_rfl le_rfl hE
      rw [prime_power_lift_self, cone_pairing_self] at this
      simpa [h, radialNorm] using this,
    fun γ j h ↦ by
      simp [h]
      exact ⟨fun g E hE ↦ tendsto_nhds_unique (((isometry_smul W.M.F g).continuous.tendsto _).comp ((A γ h).tendsto_approximating_tower hE))
        (((A γ h).tendsto_approximating_tower (hE.renameDigits g)).congr fun k ↦ (((A γ h).reindexApproximation k).eqv j g E hE).symm),
        fun _ hE ↦ by simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) (fun _ ↦ h.1) ((A γ h).tendsto_of_approximation hE)).1 0⟩,
    fun γ j β E h hE ↦ by simp [h]; exact congrArg (limUnder atTop) (funext fun k ↦ ((A γ h).reindexApproximation k).unit j β E hE),
    fun γ n j j' i h hj hj' hi E E' hE ↦ by
      simp [h]
      obtain ⟨h₁, h₂, -⟩ := locally_uniform_pair_iff.1 hE
      exact tendsto_nhds_unique (DigitRealizationLemmas.tendsto_box ((A γ h).tendsto_approximating_tower ((locally_uniform_pair_iff.1 (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE _)).1.comp (equal_fiber_sizes_truncate hj))) ((A γ h).tendsto_approximating_tower (h₂.comp (equal_fiber_sizes_truncate hj'))))
        ((DigitRealizationLemmas.tendsto_box ((A γ h).tendsto_approximating_tower (h₁.comp (equal_fiber_sizes_truncate hj))) ((A γ h).tendsto_approximating_tower (h₂.comp (equal_fiber_sizes_truncate hj')))).congr fun k ↦
          (((A γ h).reindexApproximation k).sh n j j' i hj hj' hi E E' hE).symm),
    fun γ j E h hE ↦ by simpa [h] using (A γ h).tendsto_of_approximation hE,
    fun γ γ' n j j' E h h' hj hj' hE ↦ by simpa [h, h'] using (A γ h).limitTowerPairing (A γ' h') hj hj' hE,
    fun γ j E h hE ↦ by
      rw [dif_pos h, ← partition_pairing_prefix_eq_level_mass (D := D) hp hE h.1 le_rfl, ← prime_power_lift_self ((A γ h).Z j)]
      exact tendsto_nhds_unique (ultralimit_extensionality tendsto_const_nhds ((A γ h).tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate le_rfl))))
        ((ultralimit_extensionality tendsto_const_nhds ((A γ h).tendsto_weighted_prefix_approx le_rfl hE)).congr fun k ↦
        ((exists_compatible_span_frame hp hE).span_preserves_cone_pairing (.gen .top) (((A γ h).reindexApproximation k).span le_rfl hE)).symm),
    fun η l hP hI L j E hE ↦ by
      have h := is_supported_digit_weight_window hI
      rw [dif_pos h]
      exact tendsto_nhds_unique ((A _ h).tendsto_approximating_tower hE) <| tendsto_iff_dist_tendsto_zero.2 <|
        (tendsto_iff_dist_tendsto_zero.1 ((A _ h).tendsto_weighted_prefix_approx le_rfl hE)).congr fun k ↦
        (((A _ h).reindexApproximation k).dist_eq_scaled_dist hp (window_tower_is_generated hP hI L) hE).symm⟩

