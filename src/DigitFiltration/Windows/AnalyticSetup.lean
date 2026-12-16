module

public import DigitFiltration.Lifts.FiniteAssembly
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Profiles.CombinationCores
import DigitFiltration.Projective.IndexedConvolution
public import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.ConvolutionMoments
import Filtration.Valued.StepComparisons
import ShuktaDegree.AdelicConstruction
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
public import Filtration.Partition.EntropyInputs
import RankedSubspace.IndependentSublattices
import DigitFiltration.Profiles.FiberFieldExpansion

/-! Develops flat-window approximation, stabilizer projection estimates, and projective convolutions at integer-labeled nodes. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.WeightedDigitAssembly
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}


theorem isDigitWeight_zero : IsDigitWeight p 0 := IsDigitWeight.const 0
theorem isDigitWeight_one : IsDigitWeight p 1 := IsDigitWeight.const 1
theorem is_digit_weight_finset_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, IsDigitWeight p (γ i)) :
    IsDigitWeight p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ => IsDigitWeight.add) isDigitWeight_zero h
theorem uniform_full_digit_tuple {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α => E α ω) : IsLocallyUniform fun ω (q : σ × Fin n) => zmodBaseDigit p q.2 (E q.1 ω) :=
  hE.comp (equal_fiber_sizes_of_equiv (((Equiv.refl σ).arrowCongr (.ofBijective _ (bijective_prime_power_digit_expansion n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
/-- Collects the filtrations obtained from one residue input using admissible weights at every digit. -/
def weightedDigitFiltrationSet (E : DigitSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, IsDigitWeight p (γ i)) ∧ y = weightedDigitFiltration D n γ E}

theorem weighted_digits_eq_of_eq_on_interval {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : DigitSampleSpace → ZMod (p ^ n)) :
    weightedDigitFiltration D n γ E = weightedDigitFiltration D n γ' E :=
  finset_box_fold_congr_on fun i hi => by simp_all
variable [W.IsDense] {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
include hE
theorem weighted_digit_filtration_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) (c : ℝ≥0) :
    weightedDigitFiltration D n (c • γ) E = c • weightedDigitFiltration D n γ E :=
  (weighted_digits_add_smul_pairing h h c hE).2.1
theorem weighted_digit_filtration_zero : weightedDigitFiltration D n 0 E = 0 := by
  simpa using weighted_digit_filtration_smul (D := D) hE (fun _ => isDigitWeight_zero) 0
theorem weighted_digit_filtration_set_flat : IsFlatSubcone (weightedDigitFiltrationSet D E) := by
  obtain ⟨𝒦, hCone, mem, -⟩ :=
    D.flat (E := fun i : Fin n => zmodBaseDigit p i ∘ E)
      (hE.comp (equal_fiber_sizes_of_equiv (.ofBijective _ (bijective_prime_power_digit_expansion n))))
  refine hCone.additive_cone_of_box_cone_subset ⟨⟨0, fun _ => isDigitWeight_zero, (weighted_digit_filtration_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (weighted_digit_filtration_smul hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weighted_digits_add_smul_pairing hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hCone.finset_box_fold_mem_cone fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem box_fold_eq_weighted_digit_sum {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, IsDigitWeight p (γ q i)) :
    finsetBoxFold s (fun q => weightedDigitFiltration D n (γ q) E) = weightedDigitFiltration D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weighted_digit_filtration_zero (D := D) hE).symm
  | insert a s ha ih =>
    rw [finset_box_fold_insert_of_mem_cone (weighted_digit_filtration_set_flat (D := D) hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((weighted_digits_add_smul_pairing (h a) (fun i => by
      rw [Finset.sum_apply]
      exact is_digit_weight_finset_sum fun q _ => h q i) 0 hE).1).symm
end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.WeightedDigitAssembly
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

/-- Requires each indexed window to satisfy the flat locus conditions and each earlier upper endpoint to precede the next lower endpoint. -/
structure HasDisjointFlatWindows (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, FlatLocus p η l
  disjoint_base_supports : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → windowUpperEndpoint η l ≤ lo η l'

end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.WeightedDigitAssembly

open MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

/-- Expresses invariance of a filtration convolution when the first uniform input is sheared by a multiple of the second. -/
def IsPrimePowerShearCompatible (κ : ZMod (p ^ n)) (x y : PrimePowerFiltration W n) : Prop :=
  ∀ E E', IsLocallyUniform (commonRefinement E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem joint_uniform_add_left {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : IsLocallyUniform (commonRefinement (fun ω => β * E ω + κ * E' ω) E') :=
  hE.shearTransform fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem joint_uniform_add_smul_fst_keep_snd {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) (κ : ZMod (p ^ n)) :
    IsLocallyUniform (commonRefinement (fun ω => E ω + κ * E' ω) E') :=
  hE.joint_uniform_add_fiberwise fun c => κ * c

theorem IsPrimePowerShearCompatible.smul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y) (t : ℝ≥0) :
    IsPrimePowerShearCompatible κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← smul_box_distrib, ← smul_box_distrib, h E E' hE]

theorem IsPrimePowerShearCompatible.mul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y) (χ : ZMod (p ^ n)) :
    IsPrimePowerShearCompatible (κ * χ) x y := by
  have key : ∀ m : ℕ, IsPrimePowerShearCompatible (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => simp [IsPrimePowerShearCompatible]
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by grind
      rw [e, h _ _ (joint_uniform_add_smul_fst_keep_snd hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem IsPrimePowerShearCompatible.congr {κ : ZMod (p ^ n)} {x y x' y' : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y)
    (hx : ∀ E, IsLocallyUniform E → x' E = x E) (hy : ∀ E, IsLocallyUniform E → y' E = y E) :
    IsPrimePowerShearCompatible κ x' y' := fun E E' hE => by
  rw [hx _ (joint_uniform_add_smul_fst_keep_snd hE κ).joint_uniform_fst, hx _ hE.joint_uniform_fst, hy _ hE.snd]
  aesop

theorem shear_compatible_one_iff_le {x y : PrimePowerFiltration W n} : IsPrimePowerShearCompatible 1 x y ↔ Le x y := by simp [IsPrimePowerShearCompatible, Le]








end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space DigitFiltrationStabilizerProjection
variable {Γ : Type}

namespace EntropyProjection
theorem joint_uniform_add_keep_second [Fintype Γ] [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := locally_uniform_pair_iff.1 h
  simpa only [add_comm] using (shift u' i.symm (determined_by_refl E)).1

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}
theorem stabilizer_fixed_box {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  (fixed_over_variable_is_closed_cone Z).1.box _ hx _ hy
theorem stabilizer_fixed_project (Z : DigitSampleSpace → Γ) (u : W.M.F) : IsFixedOverVariable Z (projFixedOverVariable Z u) :=
  proj_mem_closed_geodesic_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2) u
theorem projected_norm_le_add_dist (u u' : W.M.F) : radialNorm (projGloballyFixed u) ≤ radialNorm (projGloballyFixed u') + dist u u' := by
  have nonexpansive := (lipschitzWith_proj_closed_convex ((globally_fixed_is_closed_cone (X := W.M.F)).1.is_nonempty_closed_geodesic_convex globally_fixed_is_closed_cone.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at nonexpansive
  have upperTriangularBound := dist_triangle (projGloballyFixed u) (projGloballyFixed u') 0
  change radialNorm (projGloballyFixed u) ≤ dist (projGloballyFixed u) (projGloballyFixed u') + radialNorm (projGloballyFixed u') at upperTriangularBound
  change dist (projGloballyFixed u) (projGloballyFixed u') ≤ _ at nonexpansive
  linarith


end EntropyProjection
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

/-- Independent digit inputs allow their fixed replicable flat subcones to embed into a common flat subcone with additive component pairings. -/
theorem exists_joint_flat_subcone {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, IsFlatSubcone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (Z α) x) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        conePairing (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') = ∑ α, conePairing (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_uniform_indep_of_local Unit (Loc.indexedSubspaceProduct h.1)
  have z₀ : IsFixedOverVariable Z' (0 : W.M.F) := (fixed_over_variable_is_closed_cone Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    finset_box_independent_cones h ind.symm (fun α => (flat α).is_box_cone_of_additive_cone) hN hx hx' z₀ z₀
  simp at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = finsetBoxFold Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (finset_box_fold_eq_zero fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_box_fold_finset c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ α) (by simp_all)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace WeightedDigitAssembly
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, FiniteFiltrationAssembly D n η l) {σ : Type} [Fintype σ]


variable [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
  (hE : IsLocallyUniform fun ω α => E α ω)
include hE
theorem uniform_of_fiberwise_coordinate_update {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsLocallyUniform fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (equal_fiber_sizes_of_equiv f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
end WeightedDigitAssembly
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.HasIteratedValuationContraction
open MetricCone

variable {Δ : Type}





/-- Every nonempty finite alphabet has a uniform variable supported on coordinates disjoint from any prescribed finite set. -/
theorem exists_uniform_of_fresh_support (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset RichIndex) :
    ∃ (E : DigitSampleSpace → Γ) (J : Finset RichIndex), Disjoint I J ∧ IsLocallyUniform E ∧ DependsOn E (J : Set RichIndex) :=
  let ⟨E, J, hd, hE, shift_scale_tendsto_atTop⟩ := exists_fresh_uniform_block Γ I
  ⟨E, J, hd, hE, DigitProbabilityLemmas.depends_on_of_realizes_base_block shift_scale_tendsto_atTop⟩



variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}





theorem project_eq_self_of_stabilizer_fixed {Z : DigitSampleSpace → Δ} {v : W.M.F} (h : IsFixedOverVariable Z v) : projFixedOverVariable Z v = v :=
  CompleteCAT0Space.proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2) h

theorem stabilizer_fixed_box {Z : DigitSampleSpace → Δ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box_eq, hx g hg, hy g hg]

theorem stabilizer_fixed_smul {Z : DigitSampleSpace → Δ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end Shukta.DigitFiltrations.HasIteratedValuationContraction
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.Lift
open MetricCone CompleteCAT0Space

def projectionAuxiliary {Γ : Type} (Z : DigitSampleSpace → Γ) (I : Finset RichIndex) : Subgroup DigitRenamingGroup where
  carrier := {g | renameDigits g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨rename_digits_eq_iff_mem_stabilizer.2 (mul_mem (rename_digits_eq_iff_mem_stabilizer.1 hg.1) (rename_digits_eq_iff_mem_stabilizer.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.trivialObject I⟩
  inv_mem' hg := ⟨rename_digits_eq_iff_mem_stabilizer.2 (inv_mem (rename_digits_eq_iff_mem_stabilizer.1 hg.1)), hg.2.renaming_inv⟩

theorem projection_comparison_bound {Γ : Type} (Z : DigitSampleSpace → Γ) (I : Finset RichIndex) : Finite (projectionAuxiliary Z I) :=
  have := finite_renamingSubgroup I
  Finite.of_injective (fun g => (⟨g.1.1, g.2.2⟩ : renamingSubgroup I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X]
  [SMulCommClass DigitRenamingGroup ℝ≥0 X]

/-- Projects a cone point onto the common fixed-point set of a subgroup of renamings. -/
abbrev projectSubgroupFixedPoints (S : Subgroup DigitRenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u



/-- Finite-support stabilizer projections eventually lie within any positive tolerance of the full stabilizer projection. -/
theorem finite_stabilizer_project_eventually_le {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (projectSubgroupFixedPoints (projectionAuxiliary Z I) u) (projFixedOverVariable Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := exists_finite_support_proj_approx integerNodeProjectiveConv u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ projectionAuxiliary Z I', g • y = y} =
      {y | ∀ g : DigitRenamingGroup, renameDigits g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  grind

/-- Applies the sampled subgroup element at each valid index and uses the original point beyond the sample. -/
def extendSampledOrbit {S : Subgroup DigitRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

/-- The expected squared distance of a sampled orbit mean to the fixed-point projection is at most the squared radius divided by sample size. -/
theorem expected_sq_dist_orbit_mean_le (S : Subgroup DigitRenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : radialNorm u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (averageBoxPrefix (extendSampledOrbit θ u) N) (projectSubgroupFixedPoints S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ radialNorm u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (mean_orbit_dist_sq_le S u hN).trans (by gcongr)

end Cone




end Shukta.DigitFiltrations.Lift
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
/-- Evaluates projective convolution at an integer point using the given integer-labeled filtration steps. -/
def integerNodeProjectiveConv {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  projectiveConv p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end IntegerProjectiveNodes

/-- Labels the three standard projective nodes by zero, two, and three. -/
def standardTripleLabels : Fin 3 → ℕ := ![0, 2, 3]

variable {p : ℕ} [Fact p.Prime] [NeZero p]


structure GridCell (auxBatchCount : PrimeFiberFilteredSystem p) (n : ℕ) (lam η : ℝ) where
  W : PrimeFiberFilteredSystem p
  [dense : W.IsDense]
attribute [instance] GridCell.dense

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def standardTriple (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def frameOrthogonality (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem integer_node_conv_eq_projective_conv (z : Fin k → M.F) (s : ℤ) :
    integerNodeProjectiveConv p c z s = projectiveConv p (standardTriple K c) (frameOrthogonality c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem mem_standard_triple_iff {v : OnePoint K} :
    v ∈ standardTriple K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [standardTriple]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem frame_orthogonality_at_node (z : Fin k → M.F) (i : Fin k) :
    frameOrthogonality c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := by simp
  rw [frameOrthogonality, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_const_eq_card_mul {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ standardTriple K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem integer_node_conv_eq_of_node_agreement {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    integerNodeProjectiveConv p c z s = projectiveConv p (standardTriple K c) w ((s : K) : OnePoint K) :=
  (integer_node_conv_eq_projective_conv p z s).trans <| projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight => by
    obtain ⟨i, rfl⟩ := mem_standard_triple_iff.1 statusFlagWeight
    rw [frame_orthogonality_at_node hc, h]

/-- Convolution at a fixed integer point changes by at most the sum of the changes in its input steps. -/
theorem integer_node_conv_dist_le_sum (z z' : Fin k → M.F) (s : ℤ) :
    dist (integerNodeProjectiveConv p c z s) (integerNodeProjectiveConv p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [integer_node_conv_eq_projective_conv p z s, integer_node_conv_eq_projective_conv p z' s]
  exact (dist_projective_conv_le p _ _ _ _).trans_eq (by simp [sum_const_eq_card_mul hc, frame_orthogonality_at_node hc])


/-- A rank-preserving subspace map commutes with convolution at integer-labeled projective nodes. -/
theorem map_integer_node_projective_conv {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ S : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit S) = RankedSubspaceSystem.subspaceRank S) (z : Fin k → M.F)
    (s : ℤ) : integerNodeProjectiveConv p c (fun v => RankedSubspaceSystem.mapFiltration φ hφ (z v)) s = RankedSubspaceSystem.mapFiltration φ hφ (integerNodeProjectiveConv p c z s) := by
  rw [integer_node_conv_eq_projective_conv p z s, ← projective_conv_map_hom]
  exact integer_node_conv_eq_of_node_agreement p hc (fun i => congrArg (RankedSubspaceSystem.mapFiltration φ hφ) (frame_orthogonality_at_node hc z i)) s

/-- When the node matrices match the integer nodes, projective convolution agrees with evaluation in the associated frame. -/
theorem integer_node_conv_eq_frame_eval (hM : M.totalValuation = 1) (D : PolynomialFiltrations.DivisorFiltrationData M k)
    (hg : ∀ v, D.g v = PolynomialFiltrations.projectiveChartMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    integerNodeProjectiveConv p c D.z s = (D.h hM).evaluationFiber ((s : K), 1) :=
  projective_conv_eq_divisor_fiber p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_standard_triple_iff)
    (fun v => by simp [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, hg v, PolynomialFiltrations.projectiveChartMatrix, PolynomialFiltrations.toRealCoordinates]) fun v => (frame_orthogonality_at_node hc _ v).symm


end IntegerProjectiveNodes

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ Δ : Type}



theorem standard_triple_labels_injective (hp : 7 ≤ p) :
    Function.Injective fun i => ((standardTripleLabels i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [standardTripleLabels] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.IsGridStep
open MetricCone CompleteCAT0Space

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}
omit [CompleteCAT0Space X] in
theorem radial_norm_le_add_dist (x y : X) : radialNorm x ≤ radialNorm y + dist x y := by
  unfold MetricCone.radialNorm
  linarith [dist_triangle x y 0]
theorem projection_comparison_le (x y : X) : radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y :=
  by simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

end Cone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type}
theorem total_valuation_eq_one (W : FilteredSubspaceSystem K) : totalValuation (W.M.Sub Unit) = 1 := W.mass
theorem dist_centered_eq_abs_mean (x : W.M.F) : dist x.centerBySlopeMoment x = |x.slopeMoment| := by
  have e := ValuedFiltration.dist_sq_eq_centered_add_mean_diff (total_valuation_eq_one W) x.centerBySlopeMoment x
  rw [ValuedFiltration.centered_idem (total_valuation_eq_one W), dist_self, ValuedFiltration.centered_mean_eq_zero (total_valuation_eq_one W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by simp_all)
theorem stabilizer_fixed_project (Z : DigitSampleSpace → Γ) (x : W.M.F) : IsFixedOverVariable Z (projFixedOverVariable Z x) :=
  (proj_closed_cone_properties (fixed_over_variable_is_closed_cone Z).1 (fixed_over_variable_is_closed_cone Z).2 x).1

end Shukta.DigitFiltrations.IsGridStep
end
end
end





section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.Lift
open MetricCone
theorem dist_centered_eq_abs_mean {L : Type*} [NormalizedCompleteValuedLattice L] (hL : totalValuation L = 1) (x : ValuedFiltration L) :
    dist x.centerBySlopeMoment x = |x.slopeMoment| := by
  have sq := ValuedFiltration.dist_sq_eq_centered_add_mean_diff hL x.centerBySlopeMoment x
  rw [ValuedFiltration.centered_idem hL, dist_self, ValuedFiltration.centered_mean_eq_zero hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
end Shukta.DigitFiltrations.Lift
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.HasIteratedValuationContraction
open MetricCone
theorem projection_comparison_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y : X) :
    radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := by
  simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

end Shukta.DigitFiltrations.HasIteratedValuationContraction
end
end
end





section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
open MetricCone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ Θ : Type}

theorem stabilizer_fixed_box {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  (fixed_over_variable_is_closed_cone Z).1.box x hx y hy
theorem stabilizer_fixed_smul {Z : DigitSampleSpace → Γ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  HasIteratedValuationContraction.stabilizer_fixed_smul hx c



variable [W.IsDense]
theorem projection_norm_comparison {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : IsNonpositiveOnFixedPoints a)
    (ha : IsFixedOverVariable Z a) (hy : IsFixedOverVariable Z' y) (hb : IsFixedOverVariable Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  have zero : IsNonpositiveOnFixedPoints (0 : W.M.F) := by simp [IsNonpositiveOnFixedPoints]
  simpa using ((box_product_identities_of_indep h zero hN (by simp_all) (fixed_over_variable_is_closed_cone Z).1.zero ha hy hb).2.2).symm
end Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitWindowLifts
open MetricCone







theorem projection_comparison_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y : X) :
    radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := by
  simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

theorem abs_sub_radial_norm_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    |radialNorm x - radialNorm y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_centered_eq_abs_mean {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) (y : ValuedFiltration L) :
    dist y.centerBySlopeMoment y = |y.slopeMoment| :=
  Lift.dist_centered_eq_abs_mean hm y







end Shukta.DigitFiltrations.DigitWindowLifts
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitWindowLifts
open MetricCone


def chartTransformedFamily (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem interpolation_node_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (chartTransformedFamily k v : K) := by
  intro v w h
  simp [chartTransformedFamily, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem cast_shear_matrix_eq_node_matrix (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1] = PolynomialFiltrations.projectiveChartMatrix (((chartTransformedFamily k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castIntMatrix, chartTransformedFamily, PolynomialFiltrations.projectiveChartMatrix]

def configOfDistinctPoints {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (chartTransformedFamily k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z v) R) : PolynomialFiltrations.DivisorFiltrationData M k where
  g v := castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [Matrix.det_fin_two]
  pairwise_distinct_directions v w h e := h (hk (by simpa [chartTransformedFamily, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem off_nodes_of_shear_matrices {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k)
    (hg : ∀ v, D.g v = castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.IsOffDivisor ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simp_all, fun v => ?_⟩
  simp_all [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm]










end Shukta.DigitFiltrations.DigitWindowLifts
end
end
end
