module

public import NumberFieldTransfer.Sampling.ResidueTowerRecursion
public import DigitFiltration.Probability.SampleSpaces
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Windows.QuarticTiles
public import Amplification.Lifts.ResidueTowerPairings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Amplification.Lifts.CenteredComparisons
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import DigitFiltration.Replication.IndependentCones
import DigitFiltration.Profiles.GaussianMomentBoundsPart2
import DigitFiltration.Profiles.CombinationCores
import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import DigitFiltration.Probability.StabilizerGeometry
import DigitFiltration.Windows.StandardFrames
public import DigitFiltration.Windows.AnalyticSetup
import DigitFiltration.Equivariance.PrimePowerActions
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import NumberFieldTransfer.Scalars.PrimeComponents
public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.LatticeDegrees
public import ShuktaDegree.AdelicConstruction
import Filtration.Partition.GaussianPairLaws
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Amplification.Windows.InterpolationScales
public import Mathlib
public import PrimeEstimate.TiledWindowSums

/-! Proves terminal translation invariance and chooses uniformizers and tower moduli satisfying simultaneous capacity, size, and approximation bounds. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)


namespace TowerTranslationShear

theorem modular_basis_repr_sub q x y : reduceBasisCoords b q (x - y) = reduceBasisCoords b q x - reduceBasisCoords b q y := by
  simpa [reduce_basis_coords_hom_apply b] using (reduceBasisCoordsHom b q).map_sub x y

theorem modular_repr_eq_iff_sub_eq_mul q x y :
    reduceBasisCoords b q x = reduceBasisCoords b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← reduce_basis_coords_eq_zero_iff b, modular_basis_repr_sub, sub_eq_zero]

/-- The carry and its defining equality for a translated residue. -/
def geometricProfileSum (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] ρ r :
    {k : 𝓞 L // k * (q : 𝓞 L) = liftModularBasisVector b r + ρ -
      liftModularBasisVector b (r + reduceBasisCoords b q ρ)} := by
  refine Classical.indefiniteDescription _ (Ideal.mem_span_singleton'.1 ?_)
  rw [← modular_repr_eq_iff_sub_eq_mul (b := b), reduce_basis_coords_add, reduce_basis_coords_lift,
    reduce_basis_coords_lift]

/-- The equivalence translating the terminal R and Z coordinates with a correction for the carry in the R coordinate. -/
def translationShear (ρ ζ : 𝓞 L) :=
  Equiv.prodShear (Equiv.addRight (reduceBasisCoords b G.rModulus ρ))
    fun r ↦ Equiv.addRight (reduceBasisCoords b G.B₀ (ζ + (G.R' : 𝓞 L) * G.weightedSuffixSum * (geometricProfileSum b G.rModulus ρ r).1))

/-- The terminal coordinate shear translates the top residue by the corresponding linear combination of the tower ideal generators. -/
theorem top_shear_eq_add_translation ρ ζ l p :
    reduceBasisCoords b (G.M 0) (l + G.weightedSuffixSum * liftModularBasisVector b (translationShear G ρ ζ p).1 + (G.S : 𝓞 L) * liftModularBasisVector b (translationShear G ρ ζ p).2) =
      reduceBasisCoords b (G.M 0) (l + G.weightedSuffixSum * liftModularBasisVector b p.1 + (G.S : 𝓞 L) * liftModularBasisVector b p.2) +
        reduceBasisCoords b (G.M 0) (ρ * G.weightedSuffixSum + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp [translationShear, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := (geometricProfileSum b G.rModulus ρ r).1
  set w := ζ + (G.R' : 𝓞 L) * G.weightedSuffixSum * κ
  have h1 := (geometricProfileSum b G.rModulus ρ r).2
  have h2 : liftModularBasisVector b (z + reduceBasisCoords b G.B₀ w) - (liftModularBasisVector b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← modular_repr_eq_iff_sub_eq_mul (b := b), reduce_basis_coords_lift b, reduce_basis_coords_add b _ (liftModularBasisVector b z) w, reduce_basis_coords_lift b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.rModulus : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp
  rw [← reduce_basis_coords_add b, modular_repr_eq_iff_sub_eq_mul (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  grind

end TowerTranslationShear

open TowerTranslationShear in
/-- The joint distribution of the replicated top residues is invariant under coordinatewise translations from the tower ideal. -/
theorem prob_top_mem_invariant_ideal_shift {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → modularBasisCoordinates D (G.M 0))) :
    uniformEventProb (fun ω ↦ (fun j : Fin G.N ↦ top G j ω) ∈ S') =
      uniformEventProb (fun ω ↦ (fun j : Fin G.N ↦ top G j ω + reduceBasisCoords b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ hTranslationDecomposition using fun j ↦ Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k))).prodCongr
    ((Equiv.refl (modularBasisCoordinates D G.B₀)).prodCongr ((Equiv.refl (modularBasisCoordinates D G.rModulus)).prodCongr
      (Equiv.piCongrRight fun j ↦ translationShear G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.B₀ × modularBasisCoordinates D G.rModulus ×
      (Fin G.N → modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀) → Fin G.N → modularBasisCoordinates D (G.M 0) := fun y j ↦
    reduceBasisCoords b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * liftModularBasisVector b (y.1 k)) +
      G.weightedSuffixSum * liftModularBasisVector b (y.2.2.2 j).1 + (G.S : 𝓞 L) * liftModularBasisVector b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N ↦ top G j ω) = F (Y ω) := by
    intro ω
    simp [top, lam, F, Y, Finset.sum_range]
  have hShearAddsTranslation : ∀ y, F (Φ y) = fun j ↦ F y j + reduceBasisCoords b (G.M 0) (t j) := by
    intro y
    funext j
    rw [← hTranslationDecomposition j]
    exact top_shear_eq_add_translation G _ _ _ _
  have e1 := DigitProbability.eventProb_uniform_eq_indicator_average G.unitIntervalMeasure (fun y ↦ F y ∈ S')
  have e2 := DigitProbability.eventProb_uniform_eq_indicator_average
    (DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure Φ) (fun y ↦ F y ∈ S')
  change uniformEventProb (fun ω ↦ F (Y ω) ∈ S') = _ at e1
  change uniformEventProb (fun ω ↦ F (Φ (Y ω)) ∈ S') = _ at e2
  simp_rw [hShearAddsTranslation, ← fun ω j ↦ congrFun (hF ω) j] at e2
  simpa only [← hF] using e1.trans e2.symm

theorem joint_uniform_split_top_digit {j} (hj : j < G.N) : IsLocallyUniform (top G j) := by
  classical
  have h := locally_uniform_pair_iff.mp G.unitIntervalMeasure
  obtain ⟨hZ, hRest, -⟩ := locally_uniform_pair_iff.mp h.2.1
  have hCopies := (locally_uniform_pair_iff.mp hRest).2.1
  have hPair := (locally_uniform_pi_iff.mp hCopies).1 ⟨j, hj⟩
  have hXZ := locally_uniform_pair_iff.mpr ⟨h.1, hZ, h.2.2.mono
    (DigitProbabilityLemmas.determined_by_refl _) (fun _ _ h ↦ congrArg Prod.fst h)⟩
  have hRep := locally_uniform_pair_iff.mpr ⟨h.1, hPair, h.2.2.mono
    (DigitProbabilityLemmas.determined_by_refl _) (fun _ _ h ↦ congrArg (fun p ↦ p.2.2 ⟨j, hj⟩) h)⟩
  obtain ⟨hXZ', -, hIndep⟩ := locally_uniform_pair_iff.mp
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hRep
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨g, hg⟩ := conj' hXZ.1 hXZ'.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hXZ hXZ')
  let U (Z : DigitSampleSpace → modularBasisCoordinates D G.B₀) ω :=
    reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (Z ω))
  have hU : IsLocallyUniform (U G.Z) := by
    simpa only [U, large_zero_eq_lift_lam_add_top, reduce_basis_coords_lift] using G.uniform_large_coords (Nat.zero_le _)
  have hU' : IsLocallyUniform (U (G.zCopies j)) := by
    convert hU.renameDigits g using 1
    funext ω
    have hz : G.Z (g.1.symm ω) = G.zCopies j ω := congrArg Prod.snd (congrFun hg ω)
    have hLam : lam G (g.1.symm ω) = lam G ω :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [show G.X k (g.1.symm ω) = G.X k ω from
          congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, Finset.mem_range.1 hk⟩]
    change U (G.zCopies j) ω = U G.Z (g.1.symm ω)
    dsimp [U]
    rw [hz, hLam]
  have hI : Indep (U (G.zCopies j)) (G.rCopies j) := hIndep.mono (fun ω ω' h ↦ by
    have hLam : lam G ω = lam G ω' :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [show G.X k ω = G.X k ω' from congrFun (congrArg Prod.fst h) ⟨k, Finset.mem_range.1 hk⟩]
    dsimp [U]
    rw [hLam, show G.zCopies j ω = G.zCopies j ω' from congrArg Prod.snd h])
    (DigitProbabilityLemmas.determined_by_refl _)
  convert (Indep.shearTransform hU' hI
    (fun r ↦ Equiv.addRight (reduceBasisCoords b (G.M 0) (G.weightedSuffixSum * liftModularBasisVector b r)))).1 using 1
  funext ω
  simp [top, U, reduce_basis_coords_add]
  abel

end ShuktaAnalysis.Field.TowerResidueCopies
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

/-- Averaging over target translations bounds the excess event probability of the decoded sample. -/
theorem prob_diff_le_of_approx_translations {A Δ : Type} [AddCommGroup A] [AddCommGroup Δ] [Fintype Δ]
    (Z : DigitSampleSpace → A) (hZ : Loc Z) (t : Δ → A)
    (hinv : ∀ (i : Δ) (S : Set A), uniformEventProb (fun ω ↦ Z ω ∈ S) =
      uniformEventProb (fun ω ↦ Z ω + t i ∈ S))
    (κ : A → Δ) {τ} (hτ : ∀ i, uniformEventProb (fun ω ↦ κ (Z ω + t i) ≠ κ (Z ω) + i) ≤ τ) (S : Set Δ) :
    uniformEventProb (fun ω ↦ κ (Z ω) ∈ S) ≤
      (𝔼 i : Δ, uniformEventProb (fun _ ↦ i ∈ S)) + τ := by
  classical
  let p (Q : Δ → Prop) := uniformEventProb fun ω ↦ Q (κ (Z ω))
  let q (Q : Δ → Prop) (w : Δ) := uniformEventProb fun ω ↦ Q w ∧ κ (Z ω) = w
  have hsplit (Q : Δ → Prop) : p Q = ∑ w, q Q w := by
    exact (DigitProbability.eventProb_eq_sum_of_finite_values (A := fun ω ↦ Q (κ (Z ω)))
      (W := fun ω ↦ κ (Z ω)) (hZ.comp (Q ∘ κ)) (hZ.comp κ)
      (fun _ ↦ Finset.mem_univ _)).trans
      (Finset.sum_congr rfl fun w _ ↦ DigitProbability.fin_prob_congr fun ω ↦ by aesop)
  have havg : (𝔼 i : Δ, p (fun w ↦ w + i ∈ S)) =
      𝔼 i : Δ, p (fun _ ↦ i ∈ S) := by
    simp only [Finset.expect_eq_sum_div_card, hsplit]
    congr 1
    rw [Finset.sum_comm]
    calc (∑ w : Δ, ∑ i : Δ, q (fun x ↦ x + i ∈ S) w) =
        ∑ w : Δ, ∑ i : Δ, q (fun _ ↦ i ∈ S) w := by
          exact Finset.sum_congr rfl fun w _ ↦ Fintype.sum_equiv (Equiv.addLeft w) _ _ fun _ ↦ rfl
      _ = _ := Finset.sum_comm
  have hpoint (i : Δ) : p (· ∈ S) ≤ p (fun w ↦ w + i ∈ S) + τ := by
    rw [show p (· ∈ S) = uniformEventProb (fun ω ↦ κ (Z ω + t i) ∈ S) from
      hinv i (κ ⁻¹' S)]
    exact (DigitProbability.eventProb_le_add_disagreement (fun ω ↦ κ (Z ω + t i))
      (fun ω ↦ κ (Z ω) + i) (· ∈ S)).trans (add_le_add le_rfl (hτ i))
  simpa only [Finset.expect_add_distrib, Fintype.expect_const, havg] using
    Finset.expect_le_expect (s := Finset.univ) fun i _ ↦ hpoint i

end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

theorem exists_fresh_disjoint_copy_sequence {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → DigitRenamingGroup) (Y : ℕ → DigitSampleSpace → modularBasisCoordinates D N₀),
      (∀ j < G.N, (∀ k < G.n, renameDigits (g j) (G.X k) = fun ω ↦ translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ∧
        renameDigits (g j) G.Z = G.zCopies j) ∧
      IsLocallyUniform (fun ω (j : Fin G.N) ↦ Y j ω) ∧
      ∀ j < G.N, uniformEventProb (fun ω ↦ renameDigits (g j) (fun ω ↦ reduceBasisCoords b N₀ (G.has_nontrivial_field_element 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have uniformEventProb_exists_le_sum {ι : Type} s (A : ι → DigitSampleSpace → Prop) : uniformEventProb (fun ω ↦ ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, uniformEventProb (A k) := by
    unfold uniformEventProb
    have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
      aesop
    rw [h]
    exact MeasureTheory.measureReal_biUnion_finset_le _ _
  have hg : ∀ j : ℕ, ∃ g : DigitRenamingGroup, j < G.N →
      (∀ k < G.n, renameDigits g (G.X k) = fun ω ↦ translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ∧
        renameDigits g G.Z = G.zCopies j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := TowerResidueCopies.exists_reindexing_extension G hj
      exact ⟨g, fun _ ↦ hg⟩
    simp_all
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := TowerResidueCopies.exists_bounded_tower_ideal_reps G hN₀ hA hnorm
  have hc1 := G.law.one_le
  have hLogErrorTermLe : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with hFirstTermDef
  have hRepSizeLeFloor := fun r ↦ Nat.le_floor (hrep r).2.2
  set T : DigitSampleSpace → (Fin G.N → modularBasisCoordinates D (G.M 0)) := fun ω j ↦ TowerResidueCopies.top G j ω with hT
  have hloc : Loc T :=
    Loc.indexedSubspaceProduct fun j ↦ (TowerResidueCopies.joint_uniform_split_top_digit G j.2).1
  set κ : (Fin G.N → modularBasisCoordinates D (G.M 0)) → (Fin G.N → modularBasisCoordinates D N₀) := fun a j ↦ reduceBasisCoords b N₀ (liftModularBasisVector b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with hJointWrapBoundDef
  set t : (Fin G.N → modularBasisCoordinates D N₀) → (Fin G.N → modularBasisCoordinates D (G.M 0)) := fun i j ↦ reduceBasisCoords b (G.M 0) (rep (i j)) with hScaleFormula
  have hCoordinateErrorBound : ∀ (j : Fin G.N) (x : 𝓞 L), basisCoeffMaxAbs b x ≤ B →
      uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (TowerResidueCopies.top G j ω) x) ≠ liftModularBasisVector b (TowerResidueCopies.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := TowerResidueCopies.joint_uniform_split_top_digit G j.2
    exact prob_lift_translate_ne_add_le b hU ((DigitProbability.indep_const_of_local hU.1).mono (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl)) (fun _ ↦ hx)
  have hFiberBadCountLe (i : Fin G.N → modularBasisCoordinates D N₀) :
      uniformEventProb (fun ω ↦ κ (T ω + t i) ≠ κ (T ω) + i) ≤ τ := by
    let bad (j : Fin G.N) ω :=
      liftModularBasisVector b (translateModularCoords b (T ω j) (rep (i j))) ≠
      liftModularBasisVector b (T ω j) + rep (i j)
    refine (DigitProbability.uniform_event_prob_mono (B := fun ω ↦ ∃ j ∈ Finset.univ, bad j ω) ?_).trans
      ((uniformEventProb_exists_le_sum _ _).trans ?_)
    · intro ω h
      contrapose! h
      funext j
      change reduceBasisCoords b N₀ (liftModularBasisVector b (translateModularCoords b (T ω j) (rep (i j)))) =
        reduceBasisCoords b N₀ (liftModularBasisVector b (T ω j)) + i j
      rw [show _ = _ from not_not.mp (h j (Finset.mem_univ _)), reduce_basis_coords_add, (hrep _).2.1]
    · calc (∑ j : Fin G.N, uniformEventProb (bad j)) ≤ ∑ _j : Fin G.N, (Fintype.card D * B / G.M 0 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hCoordinateErrorBound j _ (hRepSizeLeFloor _)
        _ = τ := by simp [τ, nsmul_eq_mul]
  obtain ⟨E, hE, -, hJointInputFactorization⟩ := DigitProbability.exists_fresh_conditional_sampler
    (DigitProbability.local_const_variable ()) (hloc.comp κ) (fun S ↦
      prob_diff_le_of_approx_translations T hloc t
        (fun i S' ↦ TowerResidueCopies.prob_top_mem_invariant_ideal_shift G
          (fun j ↦ (hrep (i j)).1) S') κ hFiberBadCountLe {a | ((), a) ∈ S})
  refine ⟨g, fun j ω ↦ if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj ↦ hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : uniformEventProb (fun ω ↦ renameDigits (g j) (fun ω ↦ reduceBasisCoords b N₀ (G.has_nontrivial_field_element 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        uniformEventProb (fun ω ↦ ∃ k ∈ Finset.range G.n, liftModularBasisVector b (translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ≠
          liftModularBasisVector b (G.X k ω) + G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) + uniformEventProb (fun ω ↦ E ω ≠ κ (T ω)) := by
      refine DigitProbability.eventProb_le_add_of_covered fun ω hW hC ↦ ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * liftModularBasisVector b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * liftModularBasisVector b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        grind
      have integerNodeProjectiveConv : G.Z ((g j).1.symm ω) = G.zCopies j ω := congrFun (hg j hj).2 ω
      have hsum : TowerResidueCopies.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ((g j).1.symm ω)) =
          TowerResidueCopies.lam G ω + G.weightedSuffixSum * liftModularBasisVector b (G.rCopies j ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω) := by
        unfold TowerResidueCopies.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, integerNodeProjectiveConv]
        unfold weightedSuffixSum
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show reduceBasisCoords b N₀ (G.has_nontrivial_field_element 0 ((g j).1.symm ω)) = reduceBasisCoords b N₀ (liftModularBasisVector b (TowerResidueCopies.top G j ω))
      rw [TowerResidueCopies.large_zero_eq_lift_lam_add_top G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (uniformEventProb_exists_le_sum _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ≠
            liftModularBasisVector b (G.X k ω) + G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ TowerResidueCopies.prob_suffix_shift_wrap_le G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                                  ring
    · refine hJointInputFactorization.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd := G.law.card_le
      have hB := Nat.floor_le hLogErrorTermLe
      have hChosenWitnessMem : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        nlinarith
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end PrimePowerResidueTower
end ShuktaAnalysis.Field
end
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ShuktaAnalysis.Field.PrimePowerResidueTower.SingleCopyProjection
open Shukta Shukta.DigitFiltrations

theorem joint_uniform_swap {Γ₁ Γ₂ targetXCoord targetYp} [Fintype Γ₁] [Fintype Γ₂] [Fintype targetXCoord] [Fintype targetYp]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup targetXCoord] [AddCommGroup targetYp] {N : ℕ}
    (A : DigitSampleSpace → Γ₁) (B : DigitSampleSpace → Γ₂) (C : DigitSampleSpace → targetXCoord) (rCopies : ℕ → DigitSampleSpace → targetXCoord) (zCopies : ℕ → DigitSampleSpace → targetYp)
    (h : IsLocallyUniform fun ω ↦ (A ω, B ω, C ω, fun i : Fin N ↦ (rCopies i ω, zCopies i ω))) j (hj : j < N) :
    IsLocallyUniform fun ω ↦ (A ω, B ω, rCopies j ω, fun i : Fin 0 ↦ (rCopies i ω, zCopies i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × targetXCoord × (Fin N → targetXCoord × targetYp) ↦
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 ↦ i.elim0) : Γ₁ × Γ₂ × targetXCoord × (Fin 0 → targetXCoord × targetYp)))
    (fun x y ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ i.elim0))))
  have h2 := h.comp (equal_fiber_sizes_of_surjective_add_hom f (by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    aesop))
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end ShuktaAnalysis.Field.PrimePowerResidueTower.SingleCopyProjection

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- The tower inputs, terminal Z and one selected R copy are jointly uniform with the empty replication family. -/
theorem uniform_inputs_Z_selected_R_copy j (hj : j < G.N) :
    IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), G.Z ω, G.rCopies j ω, fun i : Fin 0 ↦ (G.rCopies i ω, G.zCopies i ω)) :=
  SingleCopyProjection.joint_uniform_swap _ G.Z G.R G.rCopies G.zCopies G.unitIntervalMeasure j hj

/-- The residue tower obtained by using a selected R copy as the terminal R sample and removing further replicas. -/
def selectRCopy (j : ℕ) (hj : j < G.N) : PrimePowerResidueTower b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  base_modulus_ne_zero := G.base_modulus_ne_zero
  r_factor_ne_zero := G.r_factor_ne_zero
  π := G.π
  piHouseBound := G.piHouseBound
  law := G.law
  one_le_tower_exponent := G.one_le_tower_exponent
  one_le_pi_house_bound := G.one_le_pi_house_bound
  pi_house_le_bound := G.pi_house_le_bound
  le_u := G.le_u
  scaled_r_modulus_le_base := G.scaled_r_modulus_le_base
  prime_power_dvd_base := G.prime_power_dvd_base
  X := G.X
  Z := G.Z
  R := G.rCopies j
  rCopies := G.rCopies
  zCopies := G.zCopies
  unitIntervalMeasure := G.uniform_inputs_Z_selected_R_copy j hj

theorem uniform_input_marginal {k} (hk : k < G.n) : IsLocallyUniform (G.X k) :=
  ResidueRecursion.uniform_tower_input G hk

end ShuktaAnalysis.Field.PrimePowerResidueTower

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsAdmissiblePartitionPair.selectRCopy {w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L} {G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant} {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral}
    {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) j hj :
    (G.selectRCopy j hj).IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.scale_capacity_bound, h.place_prime_eq_tower_prime, h.twisted_pi_reduces_to_zero, h.base_prime_le_T, h.tower_height_le_depth_succ, h.card_le, h.tower_factor_lower_bound, h.tower_carry_error_le_tau, h.prime_power_error_le_tau_eighth, h.r_modulus_lower_bound, h.size_le, h.lift_error_pos,
    h.share, h.total_lift_error_le_scale, h.one_le_lift_capacity, h.log_lift_ratio_le_T, h.lift_capacity_le_scale, h.two_stage_error_le_scale, h.two_stage_capacity_le_scale⟩

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.FanoErrorBounds

theorem binEntropy_le_three_mul_sqrt {x} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog_def]
  have ha := mul_log_inv_le_two_sqrt h0
  have hb := one_sub_mul_log_inv_le_self (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

/-- A fourth power probability bound and a quadratic entropy contribution bound control the Fano error by twice the target parameter. -/
theorem fano_bound_le_two_mul_of_pow_four {x T u} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (hTopTimeX : x * T ≤ u ^ 2) : fanoBound x T ≤ 2 * u := by
  unfold fanoBound
  have hb := binEntropy_le_three_mul_sqrt h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    bound
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  bound

end ShuktaAnalysis.Field.FanoErrorBounds

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Tower admissibility persists when the required capacity exponent is decreased. -/
theorem IsAdmissiblePartitionPair.antitone_in_capacity_exponent {w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L} {G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant} {c c' : ℕ} (hcc : c ≤ c') {sc : DigitApproximationScales}
    {g : IsScaledIntegral} {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.IsAdmissiblePartitionPair w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hOneLeScale := le_trans (one_le_pow₀ hSummationOrLowerBound) h.scale_capacity_bound.1.2.2.2.1
  have hBetaMulScaleGeOne : 1 ≤ g.β * sc.T := by nlinarith
  exact { h with
    scale_capacity_bound := ⟨HasAccurateScaledWindow.mono hcc h.scale_capacity_bound.1, ShuktaAnalyticData.HasScaledFieldWindow.prime_window_of_exponent_le w h.scale_capacity_bound.2 hSummationOrLowerBound hcc⟩
    tower_factor_lower_bound := le_trans (pow_le_pow_right₀ hSummationOrLowerBound hcc) h.tower_factor_lower_bound
    r_modulus_lower_bound := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBetaMulScaleGeOne hcc) (pow_nonneg sc.parameter_nonneg _)) h.r_modulus_lower_bound }

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
open Real

namespace ShuktaAnalysis.Field.TowerPairingArithmetic

set_option maxHeartbeats 800000 in
/-- The aggregate pairing inequality and tower scale estimates imply an upper bound of one divided by twice T. -/
theorem pairing_le_inv_two_T_of_aggregate {T T' N β α κ n m F X D comparisonDistanceBound shiftDistanceBound e' c : ℝ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : T ^ 8 ≤ N) (hN2 : N ≤ 2 * T ^ 8) (hβ : T ^ 20 ≤ β) (hBasisEmbeddingOrPos : e' ≤ (T' ^ 2)⁻¹) (hCardNatPos : 0 ≤ n)
    (hnm : n ≤ m) (hStepIndexBound : 24 * m ≤ T) (hκ : 0 ≤ κ) (hOutsideOrCardBound : 16 * m * κ * T ≤ 1) (hF0 : 0 ≤ F) (hF : F ≤ 3 * (T ^ 3)⁻¹)
    (hQuantityNonneg : 0 ≤ X) (hX : X ≤ m * (2 * √T)) (hD0 : 0 ≤ D) (hD : D ≤ β * X)
    (hComparisonDistanceLe : comparisonDistanceBound ≤ n * β / T' + 20 * e' * β) (hNonzeroLatticeNormLower : shiftDistanceBound ≤ 2 * n * β / T' + 20 * n * e' * β)
    (hc0 : 0 ≤ c) (hc : c ≤ T ^ 2)
    (hNormEstimate : N * (β * α - (β * (m * κ) + √T' * (comparisonDistanceBound + shiftDistanceBound) + 2 * F * β * X)) ≤
      (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D +
        10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)) :
    α ≤ 1 / (2 * T) := by
  have hTargetNonzero : 0 < T := by linarith
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hScalarNeZero := lt_of_lt_of_le (by positivity) hN1
  have hStrictNondegeneracy := lt_of_lt_of_le (by positivity) hβ
  set v := β / T
  set L := log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)
  have hv : 0 ≤ v := by positivity
  have hm0 := le_trans hCardNatPos hnm
  have hScaleComparisonBound : √T ≤ T / 10 := by
    have hAuxiliaryNumericBound : (10 : ℝ) ≤ √T := by
      rw [show (10 : ℝ) = √((10 : ℝ) ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    have h := mul_self_sqrt hTargetNonzero.le
    nlinarith
  have hSqrtOrPowerScaleRelation : √T' = T ^ 10 := by
    rw [hT', show T ^ 20 = (T ^ 10) ^ 2 by ring, sqrt_sq (by positivity)]
  have hsN : √(N * T) ≤ N * (T ^ 3)⁻¹ := by
    have hTPowSevenLeN : T ^ 7 ≤ N := le_trans (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)) hN1
    exact (sqrt_le_sqrt (by
      rw [show (N * (T ^ 3)⁻¹) ^ 2 = N ^ 2 / T ^ 6 by field_simp
                                                      try ring, le_div_iff₀ (by positivity)]
      calc N * T * T ^ 6 = N * T ^ 7 := by ring
        _ ≤ N * N := mul_le_mul_of_nonneg_left hTPowSevenLeN hScalarNeZero.le
        _ = N ^ 2 := by ring)).trans_eq (sqrt_sq (by positivity))
  have hTotalBudgetLeLS : X ≤ T ^ 2 / 120 := by
    calc X ≤ m * (2 * √T) := hX
      _ ≤ m * (T / 5) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ (T / 24) * (T / 5) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 2 / 120 := by ring
  have hCoarseFactorUpper := le_trans hD (mul_le_mul_of_nonneg_left hTotalBudgetLeLS hStrictNondegeneracy.le)
  have hAD : (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 / 120) * N * v := by
    calc (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 * N * (T ^ 3)⁻¹) * (β * (T ^ 2 / 120)) :=
          by bound
      _ = (11 / 120) * N * v := by dsimp [v]; field_simp <;> ring
  have hLogArgumentLeTPow17 : 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 ≤ T ^ 17 := by
    have hTermwiseComparison : (400 : ℝ) ≤ T ^ 2 := by nlinarith
    calc 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 = 100 * N * (T + 1) * T ^ 6 := by field_simp
                                                                               try ring
      _ ≤ 100 * (2 * T ^ 8) * (2 * T) * T ^ 6 := by gcongr <;> linarith
      _ = 400 * T ^ 15 := by ring
      _ ≤ T ^ 2 * T ^ 15 := by gcongr
      _ = T ^ 17 := by ring
  have hLogScaleLeTime : log T ≤ 2 * √T := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hTargetNonzero)
    rw [log_sqrt hTargetNonzero.le] at h
    linarith
  have log_node_abs_le_sq : L ≤ (17 / 5) * T := by
    calc L ≤ log (T ^ 17) := log_le_log (by positivity) hLogArgumentLeTPow17
      _ = 17 * log T := by rw [log_pow]
                           norm_num
      _ ≤ (17 / 5) * T := by linarith
  have hLogArgumentGeOne : 0 ≤ L := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((T ^ 3)⁻¹) ^ 2 ≤ 1 := by
      bound
    have hOneLeParamN := le_trans (one_le_pow₀ hSummationOrLowerBound) hN1
    bound
  have hE : 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * L ≤
      (1 / 6) * N * v := by
    rw [div_inv_eq_mul]
    have hPolynomialOverheadBound : (100000000 : ℝ) ≤ T ^ 4 := by
      calc (100000000 : ℝ) = 100 ^ 4 := by norm_num
        _ ≤ T ^ 4 := by gcongr
    have hβ' : 816 * 10 ^ 5 * T ^ 16 ≤ β := by
      calc 816 * 10 ^ 5 * T ^ 16 ≤ T ^ 4 * T ^ 16 := by gcongr
                                                        linarith
        _ = T ^ 20 := by ring
        _ ≤ β := hβ
    calc 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 * L
        ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 * ((17 / 5) * T) :=
          mul_le_mul (by
      gcongr
      linarith) log_node_abs_le_sq hLogArgumentGeOne (by positivity)
      _ = (68 * 10 ^ 5) * N * (N * T ^ 7) := by ring
      _ ≤ (68 * 10 ^ 5) * N * (2 * T ^ 8 * T ^ 7) := by gcongr
      _ = N * ((136 * 10 ^ 5) * T ^ 15) := by ring
      _ ≤ N * ((1 / 6) * v) := mul_le_mul_of_nonneg_left (by
      rw [show (1 / 6) * v = β / (6 * T) by dsimp [v]; field_simp, le_div_iff₀ (by positivity)]
      linarith) hScalarNeZero.le
      _ = (1 / 6) * N * v := by ring
  have hSourceIndexRelation : β * (m * κ) ≤ (1 / 16) * v := by
    calc β * (m * κ) ≤ β * (1 / (16 * T)) := mul_le_mul_of_nonneg_left (by
      rw [le_div_iff₀ (by positivity)]
      linarith) hStrictNondegeneracy.le
      _ = (1 / 16) * v := by dsimp [v]; field_simp
  have hDistanceTermLeSixteenth : √T' * (comparisonDistanceBound + shiftDistanceBound) ≤ (1 / 16) * v := by
    have hT'₀ : 0 < T' := by rw [hT']; positivity
    have h20 : (20 : ℝ) ≤ T' := by
      rw [hT']
      exact (show 20 ≤ T by linarith).trans (le_self_pow₀ hSummationOrLowerBound (by decide))
    have he : 20 * e' ≤ 1 / T' := calc
      _ ≤ 20 * (T' ^ 2)⁻¹ := by gcongr
      _ ≤ T' * (T' ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp
    have hdist : comparisonDistanceBound + shiftDistanceBound ≤ (4 * n + 1) * β / T' := by
      linear_combination (norm := (field_simp <;> ring_nf <;> norm_num)) hComparisonDistanceLe + hNonzeroLatticeNormLower +
        (β + n * β) * he
    rw [hSqrtOrPowerScaleRelation]
    calc _ ≤ T ^ 10 * ((4 * n + 1) * β / T') := by gcongr
      _ ≤ T ^ 10 * ((T / 5) * β / T') := by gcongr; linarith
      _ = v / (5 * T ^ 8) := by rw [hT']; dsimp [v]; field_simp
      _ ≤ v / 16 := by
        have h := (show (100 : ℝ) ≤ T from hT).trans (le_self_pow₀ hSummationOrLowerBound (by decide : (8 : ℕ) ≠ 0))
        exact div_le_div_of_nonneg_left hv (by norm_num) (by linarith)
      _ = _ := by ring
  have hFanoTermLeTwentieth : 2 * F * β * X ≤ (1 / 20) * v := by
    calc 2 * F * β * X ≤ 2 * (3 * (T ^ 3)⁻¹) * β * (T ^ 2 / 120) := by gcongr
      _ = (1 / 20) * v := by dsimp [v]; field_simp <;> ring
  have hα : β * α ≤ v / 2 := by
    apply le_of_mul_le_mul_left ?_ hScalarNeZero
    have h := mul_nonneg hScalarNeZero.le hv
    linear_combination hNormEstimate + hAD + hE +
      N * (hSourceIndexRelation + hDistanceTermLeSixteenth + hFanoTermLeTwentieth) + (1 / 15 : ℝ) * h
  apply le_of_mul_le_mul_left ?_ hStrictNondegeneracy
  calc β * α ≤ v / 2 := hα
    _ = β * (1 / (2 * T)) := by dsimp [v]; field_simp

end ShuktaAnalysis.Field.TowerPairingArithmetic
end
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem exists_uniform_indep_of_local (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) piHouseBound
    (law : HasIntegralBasisBounds b c) (he : 1 ≤ e) (hPiHouseBoundNonneg : 1 ≤ piHouseBound) (hπ : ∀ k, NumberField.house (π k : L) ≤ piHouseBound)
    (hu : c ^ 4 * piHouseBound ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * piHouseBound * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : DigitSampleSpace → Δ) (hLiftedUnitInputDef : Loc Z₀) :
    ∃ G : PrimePowerResidueTower b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.piHouseBound = piHouseBound ∧
      Indep (fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω)))
        Z₀ := by
  classical
  obtain ⟨E, hE, hi⟩ := Shukta.DigitFiltrations.exists_uniform_indep_of_local
    (((k : Fin n) → modularBasisCoordinates D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × modularBasisCoordinates D B₀ ×
      modularBasisCoordinates D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → modularBasisCoordinates D ((q₀ : ℕ) ^ (2 * e * n) * R') × modularBasisCoordinates D B₀)) hLiftedUnitInputDef
  let G : PrimePowerResidueTower b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, piHouseBound := piHouseBound, law := law,
      one_le_tower_exponent := he, one_le_pi_house_bound := hPiHouseBoundNonneg, pi_house_le_bound := hπ, le_u := hu, scaled_r_modulus_le_base := hB, prime_power_dvd_base := hdvd,
      X := fun k ω ↦ if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω ↦ (E ω).2.1
      R := fun ω ↦ (E ω).2.2.1
      rCopies := fun j ω ↦ if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      zCopies := fun j ω ↦ if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      unitIntervalMeasure := by
        simp_all }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  aesop

end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.UniformizerSelection

variable {L : Type} [Field L] [NumberField L]

/-- Chooses an element of valuation one at the selected prime that avoids every other prime above the same rational prime. -/
theorem exists_uniformizer_avoiding_others (q₀ : Nat.Primes) 𝔮 (hPrimeIdealQ : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯 := by
  classical
  have hScalarSignOrAnnihilation : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.2.ne_zero
  have hmem : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 →
      𝔯 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset := by
    intro 𝔯 hPrimeFactorIdeal hr
    exact Multiset.mem_toFinset.2
      ((Ideal.mem_normalizedFactors_iff (by
    simp_all)).2 ⟨hPrimeFactorIdeal, (Ideal.span_singleton_le_iff_mem _).2 hr⟩)
  obtain ⟨π₀, hπ₀, hPiZeroNotMemSquare⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self 𝔮 (by
    aesop) hPrimeIdealQ.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset) id
    (fun 𝔯 ↦ if 𝔯 = 𝔮 then 2 else 1)
    (fun 𝔯 hPrimeFactorIdeal ↦ UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 (Multiset.mem_toFinset.1 hPrimeFactorIdeal))
    (fun _ _ _ _ hij ↦ hij)
    (fun 𝔯 ↦ if (𝔯 : Ideal (𝓞 L)) = 𝔮 then π₀ else 1)
  have hChosenCongruentModSquare : y - π₀ ∈ 𝔮 ^ 2 := by grind
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa using 𝔮.add_mem (Ideal.pow_le_self two_ne_zero hChosenCongruentModSquare) hπ₀
  · intro hy2
    exact hPiZeroNotMemSquare (by simpa using (𝔮 ^ 2).sub_mem hy2 hChosenCongruentModSquare)
  · intro 𝔯 hPrimeFactorIdeal hr hSideCondition hChosenMemOtherPrime
    have h1 : y - 1 ∈ 𝔯 := by simpa [hSideCondition] using hy 𝔯 (hmem 𝔯 hPrimeFactorIdeal hr)
    exact hPrimeFactorIdeal.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔯.sub_mem hChosenMemOtherPrime h1))

end ShuktaAnalysis.Field.PrimePowerResidueTower.UniformizerSelection
namespace ShuktaAnalysis.Field.PrimePowerResidueTower

namespace IdealPowerBounds
variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

/-- Containment in a nonzero ideal follows from containment in every prime power containing that ideal. -/
theorem ideal_le_of_le_prime_powers {I J} (hI : I ≠ ⊥)
    (h : ∀ 𝔯 : Ideal R, 𝔯.IsPrime → 𝔯 ≠ ⊥ → ∀ m : ℕ, I ≤ 𝔯 ^ m → J ≤ 𝔯 ^ m) : J ≤ I := by
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hI]
  intro P hp
  have hm := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI
  rw [hm]
  exact le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.2
    (h P (Ideal.isPrime_of_prime hp) hp.ne_zero _
      (Ideal.le_of_dvd (pow_dvd_of_le_emultiplicity hm.ge))))

/-- Bounds the order of a product by the sum of the upper bounds on the factor orders. -/
theorem prod_not_mem_prime_pow_sum_add_one {ι : Type*} {𝔯 : Ideal R} (hp : Prime 𝔯) s (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∉ 𝔯 ^ (o i + 1)) : ∏ i ∈ s, f i ∉ 𝔯 ^ (∑ i ∈ s, o i + 1) := by
  simp only [← Ideal.dvd_span_singleton, pow_dvd_iff_le_emultiplicity, Nat.cast_add, Nat.cast_one,
    not_le, ENat.lt_natCast_add_one_iff] at h ⊢
  rw [← Ideal.prod_span_singleton, Finset.emultiplicity_prod hp, Nat.cast_sum]
  exact Finset.sum_le_sum h

theorem prod_ideals_le_pow_sum {ι} 𝔯 s (Q : ι → Ideal R) (o : ι → ℕ)
    (h : ∀ i ∈ s, Q i ≤ 𝔯 ^ o i) : ∏ i ∈ s, Q i ≤ 𝔯 ^ (∑ i ∈ s, o i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod h

end IdealPowerBounds

open IdealPowerBounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

/-- Bounds the norm of the ideal generated by the weighted suffix sum and tower power using the prescribed prime valuations. -/
theorem abs_norm_tower_span_le_prime_pow (q₀ : Nat.Primes) (e n : ℕ) (π : ℕ → 𝓞 L) (initialPrimeIdeal laterPrimeIdeal : Ideal (𝓞 L))
    (h₀ : Ideal.absNorm initialPrimeIdeal = q₀) (h₁ : Ideal.absNorm laterPrimeIdeal = q₀) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hπ₀ : π 0 ∈ initialPrimeIdeal ∧ π 0 ∉ initialPrimeIdeal ^ 2) (hπ₁ : ∀ k, 1 ≤ k → k < n → π k ∈ laterPrimeIdeal ∧ π k ∉ laterPrimeIdeal ^ 2)
    (hInitialPiAvoidOtherPrimes : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ initialPrimeIdeal → π 0 ∉ 𝔯)
    (hLaterPiAvoidOtherPrimes : ∀ k, 1 ≤ k → k < n → ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ laterPrimeIdeal →
      π k ∉ 𝔯) :
    Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n,
        (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k n, π j,
      (((q₀ : ℕ) : 𝓞 L) ^ (2 * e)) ^ n}) ≤ (q₀ : ℕ) ^ n := by
  classical
  set s : 𝓞 L := ((q₀ : ℕ) : 𝓞 L) ^ (2 * e) with hs
  set f : ℕ → 𝓞 L := fun k ↦ s ^ k * ∏ j ∈ Finset.Ico k n, π j with hf
  set Q : ℕ → Ideal (𝓞 L) := fun j ↦ if j = 0 then initialPrimeIdeal else laterPrimeIdeal with hQ
  have hmem : ∀ j < n, π j ∈ Q j ∧ π j ∉ Q j ^ 2 := by
    grind
  have hout : ∀ j < n, ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ Q j → π j ∉ 𝔯 := by
    grind
  have shift_scale_tendsto_atTop : Ideal.absNorm (∏ j ∈ Finset.range n, Q j) = (q₀ : ℕ) ^ n := by
    rw [map_prod, Finset.prod_congr rfl (g := fun _ ↦ (q₀ : ℕ)) (fun j _ ↦ by
      grind)]
    simp
  have hScalarSignOrAnnihilation : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.prop.ne_zero
  have hStridePowerMemSpan : s ^ n ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hI : Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} ≠ ⊥ := by
    simp_all
  exact Nat.le_of_dvd (pow_pos q₀.prop.pos _) (by
    rw [← shift_scale_tendsto_atTop]
    exact map_dvd _ (Ideal.dvd_iff_le.2 (by
    refine ideal_le_of_le_prime_powers hI fun 𝔯 hPrimeFactorIdeal hSideCondition m hm ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hp := Ideal.prime_of_isPrime hSideCondition hPrimeFactorIdeal
    have hStridePowerMemPrime := Ideal.pow_le_self hm0.ne' (hm hStridePowerMemSpan)
    have hqr := hPrimeFactorIdeal.mem_of_pow_mem _ (hPrimeFactorIdeal.mem_of_pow_mem _ hStridePowerMemPrime)
    set o : ℕ → ℕ := fun j ↦ if 𝔯 = Q j then 1 else 0 with ho
    have hSourceIndexRelation : ∀ j, o j ≤ 1 := fun j ↦ by by_cases h : 𝔯 = Q j <;> simp [o, h]
    have horder j (hj : j < n) : π j ∈ 𝔯 ^ o j ∧ π j ∉ 𝔯 ^ (o j + 1) := by
      by_cases h : 𝔯 = Q j
      · simpa [o, h] using hmem j hj
      · simpa [o, h] using hout j hj 𝔯 hPrimeFactorIdeal hqr h
    have hIdealLeMaximalOrBound j : Q j ≤ 𝔯 ^ o j := by
      by_cases h : 𝔯 = Q j <;> simp [o, h]
    set V := ∑ j ∈ Finset.range n, o j with hV
    have hPointwiseTermControl : ∀ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := by
      intro k hk
      have hCastLower := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hk)
      have hIndexBound := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      have hsk : s ^ k ∈ 𝔯 ^ (2 * e * k) := by
        rw [hs, ← pow_mul]
        exact Ideal.pow_mem_pow hqr _
      have hP : ∏ j ∈ Finset.Ico k n, π j ∈ 𝔯 ^ (∑ j ∈ Finset.Ico k n, o j) :=
        by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Ideal.prod_mem_prod fun j hj ↦ (horder j (Finset.mem_Ico.1 hj).2).1
      have hsum : ∑ j ∈ Finset.range k, o j + ∑ j ∈ Finset.Ico k n, o j = V :=
        Finset.sum_range_add_sum_Ico _ hIndexBound.le
      have hk : ∑ j ∈ Finset.range k, o j ≤ k := by
        calc ∑ j ∈ Finset.range k, o j ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ ↦ hSourceIndexRelation j
          _ = k := by simp
      have hRescaledTermFormula : k + 1 ≤ 2 * e * k := by
        have := Nat.mul_le_mul_right k he
        rw [one_mul] at this
        nlinarith
      refine Ideal.pow_le_pow_right (show V + 1 ≤ 2 * e * k + ∑ j ∈ Finset.Ico k n, o j by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul hsk hP
    have hExponentLeTotalOrder : m ≤ V := by
      by_contra hlt
      push_neg at hlt
      have hbe : ∑ k ∈ Finset.range n, f k ∈ 𝔯 ^ (V + 1) := Ideal.pow_le_pow_right hlt (hm (Ideal.subset_span (by simp)))
      have hFunctionalEquationData : ∑ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := Ideal.sum_mem _ hPointwiseTermControl
      have h0 : f 0 ∈ 𝔯 ^ (V + 1) := by
        have := Ideal.sub_mem _ hbe hFunctionalEquationData
        rwa [← Finset.add_sum_erase _ f (Finset.mem_range.2 hn), add_sub_cancel_right] at this
      apply prod_not_mem_prime_pow_sum_add_one hp (Finset.range n) π o (fun j hj ↦ (horder j (Finset.mem_range.1 hj)).2)
      have hNonnegOrNonzero : f 0 = ∏ j ∈ Finset.range n, π j := by
        rw [hf]
        simp only [pow_zero, one_mul]
        rw [Finset.range_eq_Ico]
      rwa [hNonnegOrNonzero] at h0
    calc ∏ j ∈ Finset.range n, Q j ≤ 𝔯 ^ V := prod_ideals_le_pow_sum _ _ _ _ fun j _ ↦ hIdealLeMaximalOrBound j
      _ ≤ 𝔯 ^ m := Ideal.pow_le_pow_right hExponentLeTotalOrder)))

/-- Chooses a uniformizer avoiding the other primes above the rational prime with house bounded by the squared basis constant and prime. -/
theorem exists_uniformizer_house_le {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c) (q₀ : Nat.Primes)
    𝔮 (hPrimeIdealQ : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      NumberField.house (π : L) ≤ c ^ 2 * ((q₀ : ℕ) : ℝ) ^ 2 := by
  classical
  obtain ⟨x, hx, hsq, havoid⟩ := UniformizerSelection.exists_uniformizer_avoiding_others q₀ 𝔮 hPrimeIdealQ hq
  set y := liftModularBasisVector b (reduceBasisCoords b ((q₀ : ℕ) ^ 2) x)
  have hdiff (I : Ideal (𝓞 L)) (hI : (((q₀ : ℕ) : 𝓞 L) ^ 2) ∈ I) : x - y ∈ I :=
    (Ideal.span_singleton_le_iff_mem I).2 (by simpa using hI)
      ((TowerResidueCopies.TowerTranslationShear.modular_repr_eq_iff_sub_eq_mul (b := b) _ _ _).1
        (reduce_basis_coords_lift b _).symm)
  have hdiff' (I : Ideal (𝓞 L)) (hI : ((q₀ : ℕ) : 𝓞 L) ∈ I) : x - y ∈ I :=
    hdiff I (Ideal.pow_le_self two_ne_zero (Ideal.pow_mem_pow hI 2))
  have he : x = y + (x - y) := by ring
  refine ⟨y, ?_, ?_, ?_, (hb.house_le_sq_const_mul_max_coeff y).trans ?_⟩
  · convert 𝔮.sub_mem hx (hdiff' 𝔮 hq) using 1 <;> ring
  · intro h
    exact hsq (by rw [he]; exact Ideal.add_mem _ h (hdiff _ (Ideal.pow_mem_pow hq 2)))
  · intro I hI hqI hne hy
    exact havoid I hI hqI hne (by rw [he]; exact Ideal.add_mem _ hy (hdiff' _ hqI))
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (basis_max_coeff_lift_lt_modulus b _).le) (sq_nonneg c)

end ShuktaAnalysis.Field.PrimePowerResidueTower
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction

/-- Chooses the tower exponent and terminal moduli meeting the size, divisibility and relative approximation requirements for the target modulus. -/
theorem exists_tower_moduli_near_target (q₀ : Nat.Primes) {R} {T X W V d β} {M : ℕ} (hR : 0 < R)
    (hT : 1 ≤ T) (hq₀ : ((q₀ : ℕ) : ℝ) ≤ T) (hX : 1 ≤ X) (hW : 0 ≤ W) (hV : 1 ≤ V) (hd : 1 ≤ d) (hβ : 1 ≤ β)
    (hM : (T * X) ^ (4 * R + 1) * (W + 1) * (V + 4 * d * β) ≤ (M : ℝ)) :
    ∃ e R' B₀ : ℕ, 1 ≤ e ∧ 0 < R' ∧ 0 < B₀ ∧ (q₀ : ℕ) ^ e ∣ B₀ ∧
      X ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ) ∧ (((q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ T * X ∧
      W ≤ (((q₀ : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) ∧
      V * (((q₀ : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ) ∧
      (q₀ : ℕ) ^ (2 * e * R) * B₀ ≤ M ∧
      4 * d * β * ((M : ℝ) - (((q₀ : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ)) ≤ (M : ℝ) := by
  classical
  set q : ℕ := (q₀ : ℕ) with hTargetQDef
  have hUpperEndpoint := q₀.2.two_le
  have hLowerEndpoint : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  obtain ⟨e, he1, hSeqDefectEq, hTimeScaleRelation⟩ :
      ∃ e : ℕ, 1 ≤ e ∧ X ≤ (q : ℝ) ^ e ∧ (q : ℝ) ^ e ≤ T * X := by
    obtain ⟨i, hi, hj⟩ := exists_nat_pow_near hX hLowerEndpoint
    exact ⟨i + 1, by omega, hj.le, by rw [pow_succ']; gcongr⟩
  have hOneLeTMulX := one_le_mul_of_one_le_of_one_le hT hX
  have hTMulXNonneg : 0 ≤ T * X := by linarith
  have hu1 := hX.trans hSeqDefectEq
  have hSR : (q : ℝ) ^ (2 * e * R) = ((q : ℝ) ^ e) ^ (2 * R) := by
    rw [← pow_mul]
    congr 1
    ring
  have hS1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * e * R) := by
    rw [hSR]
    exact one_le_pow₀ hu1
  have hSP : (q : ℝ) ^ (2 * e * R) ≤ (T * X) ^ (2 * R) := by
    rw [hSR]
    exact pow_le_pow_left₀ (by linarith) hTimeScaleRelation _
  obtain ⟨R', hRFactorPos, hWLeRFactor, hEnlargedCutoffUpper⟩ : ∃ R' : ℕ, 0 < R' ∧ W ≤ (R' : ℝ) ∧ (R' : ℝ) ≤ W + 1 := by
    refine ⟨max 1 ⌈W⌉₊, by omega, ?_, ?_⟩
    · exact (Nat.le_ceil W).trans (by exact_mod_cast le_max_right _ _)
    · rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hW).le
  obtain ⟨k, r, hNatModulusDivRem, hr⟩ : ∃ k r : ℕ, M = q ^ (2 * e * R) * q ^ e * k + r ∧
      r < q ^ (2 * e * R) * q ^ e :=
    ⟨M / (q ^ (2 * e * R) * q ^ e), M % (q ^ (2 * e * R) * q ^ e),
      (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by positivity)⟩
  have hModulusDecomposition : (M : ℝ) = (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e * (k : ℝ) + (r : ℝ) := by
    rw [hNatModulusDivRem]
    push_cast
    ring
  have hrR : (r : ℝ) < (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e := by exact_mod_cast hr
  let P := (T * X) ^ (4 * R + 1)
  change P * (W + 1) * (V + 4 * d * β) ≤ M at hM
  have hA : (q : ℝ) ^ (2 * e * R) * (V * ((q : ℝ) ^ (2 * e * R) * R')) ≤ P * (W + 1) * V := by
    have hP : ((q : ℝ) ^ (2 * e * R)) ^ 2 ≤ P := by
      calc _ ≤ ((T * X) ^ (2 * R)) ^ 2 := by gcongr
        _ ≤ P := by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeTMulX (by omega)
    calc _ = ((q : ℝ) ^ (2 * e * R)) ^ 2 * R' * V := by ring
      _ ≤ _ := by gcongr
  have hGap : (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ P * (W + 1) := by
    calc _ ≤ (T * X) ^ (2 * R) * (T * X) := by gcongr
      _ ≤ P := by rw [← pow_succ]; exact pow_le_pow_right₀ hOneLeTMulX (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hDB : (1 : ℝ) ≤ 4 * d * β := by nlinarith
  have hRounding : (r : ℝ) * (4 * d * β) ≤ P * (W + 1) * (4 * d * β) := by gcongr; exact hrR.le.trans hGap
  have hrMargin : (r : ℝ) ≤ P * (W + 1) * (4 * d * β) := by nlinarith
  have hPositiveMargin : V * ((q : ℝ) ^ (2 * e * R) * R') ≤ (q : ℝ) ^ e * k :=
    le_of_mul_le_mul_left (by linarith only [hA, hrMargin, hM, hModulusDecomposition])
      (show 0 < (q : ℝ) ^ (2 * e * R) by positivity)
  have hR' : (1 : ℝ) ≤ R' := by exact_mod_cast hRFactorPos
  have hOneLeVMulRModulus : (1 : ℝ) ≤ V * ((q : ℝ) ^ (2 * e * R) * R') :=
    one_le_mul_of_one_le_of_one_le hV (one_le_mul_of_one_le_of_one_le hS1 hR')
  refine ⟨e, R', q ^ e * k, he1, hRFactorPos, ?_, dvd_mul_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) < ((q ^ e * k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h0
  · push_cast; exact hSeqDefectEq
  · push_cast; exact hTimeScaleRelation
  · push_cast
    have h1 : (1 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hRFactorPos
    nlinarith
  · push_cast; exact hPositiveMargin
  · rw [hNatModulusDivRem, ← mul_assoc]
    exact Nat.le_add_right _ _
  · push_cast
    have hdiff : (M : ℝ) - (q : ℝ) ^ (2 * e * R) * ((q : ℝ) ^ e * k) = r := by
      linarith only [hModulusDecomposition]
    rw [hdiff]
    have : 0 ≤ P * (W + 1) * V := by positivity
    nlinarith

/-- The initial scale growth bound guarantees enough room in the target modulus for the tower construction. -/
theorem tower_modulus_requirement_le_target {T β Y fieldConstant q d M} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (hRequiredLowerEstimate : 1 ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ T) (hLowerEndpoint : 1 ≤ q) (hq : q ≤ T) (hDerivedBoundOrVanishing : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, hFirstTermDef⟩ : ∃ B : ℝ, B = β * T := by simp
  rw [← hFirstTermDef] at hM
  have hScaleTLeBaseB : T ≤ B := by nlinarith
  have hScaleLeBlockCount : β ≤ B := by nlinarith
  have hHundredLeBaseB := le_trans hT hScaleTLeBaseB
  have hB1 : 1 ≤ B := by linarith
  have hBasisConstantLeB := data_const_le_T.trans hScaleTLeBaseB
  have hModulusFactorRel := hq.trans hScaleTLeBaseB
  have hChosenWitnessMem := hd.trans hScaleTLeBaseB
  have hStructuralCompatibility : (R : ℝ) ≤ n + 1 := by exact_mod_cast hR
  have hPositiveMargin : 8 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have h32 : 32 * ((R : ℝ) + 1) ≤ B ^ 2 := by nlinarith
  have hYPowLower : 1 ≤ Y ^ n := one_le_pow₀ hY
  have hModifiedTermAtOne : T * ((T ^ 20) ^ c₁ * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β)) ≤
      B ^ (20 * c₁ + 13) := by
    calc T * ((T ^ 20) ^ c₁ * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))
        ≤ B * ((B ^ 20) ^ c₁ * (B ^ 4 * (B ^ 2 * B ^ 2)) * (B ^ 2 * B * B)) := by
          gcongr
      _ = B ^ (20 * c₁ + 13) := by ring
  have hE : 4 * R + 1 ≤ 5 * (n + 1) := by omega
  have hTowerLeadingPowerLe :=
    (pow_le_pow_left₀ (by positivity) hModifiedTermAtOne _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have hBetaMulScaleGeOne : β * T ^ 20 ≤ B ^ 20 := by
    rw [hFirstTermDef, mul_pow]
    bound
  have hP : 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ (20 * c₁ + 4) := by
    calc 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ ≤ B ^ 2 * B * B * (B ^ 20) ^ c₁ := by
          gcongr
      _ = B ^ (20 * c₁ + 4) := by ring
  have hk : B ^ (20 * c₁ + 4) + 1 ≤ B ^ (20 * c₁ + 5) := by
    have h1 : 1 ≤ B ^ (20 * c₁ + 4) := one_le_pow₀ hB1
    have h2 : B ^ (20 * c₁ + 5) = B ^ (20 * c₁ + 4) * B := by ring
    rw [h2]
    nlinarith
  have hNodeFrameOrNormIdentity : 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1 ≤ Y ^ n * B ^ (20 * c₁ + 5) := by
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have hFinalFactorLeBNinth : fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := by bound
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have hPointwiseFormula : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := by simp_all
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

private theorem lift_power_bound {T β : ℝ} {a aH cH : ℕ} (hT : 0 ≤ T) (hβ : 1 ≤ β)
    (ha : 1 ≤ a) (hAH : aH = a * cH) : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  rw [hAH, ← Nat.mul_succ, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (ShuktaAnalysis.ResidueTowerConstruction.const_mul_pow_le_of_gap_bound hβ hT ha) _

private theorem tower_quotient_bound {T β G : ℝ} {a b : ℕ} (hT : 0 ≤ T) (hβ : 1 ≤ β)
    (hG : G ≤ (β * T) ^ b) : G / (T ^ a)⁻¹ ≤ (β * T) ^ (b + a) := by
  rw [div_inv_eq_mul, pow_add]
  exact mul_le_mul hG (pow_le_pow_left₀ hT (le_mul_of_one_le_left hT hβ) _)
    (by positivity) (by positivity)

private theorem tower_quotient_pow_bound {T β G Λ : ℝ} {a b c : ℕ} (hT : 1 ≤ T) (hβ : 1 ≤ β)
    (hG0 : 0 ≤ G) (hG : G ≤ (β * T) ^ b) (hc : 20 * (b + a) ≤ c) (hΛ : (β * T) ^ c ≤ Λ) :
    (G / (T ^ a)⁻¹) ^ 20 ≤ Λ := by
  calc _ ≤ ((β * T) ^ (b + a)) ^ 20 :=
      pow_le_pow_left₀ (by positivity) (tower_quotient_bound (by linarith) hβ hG) _
    _ = (β * T) ^ (20 * (b + a)) := by ring
    _ ≤ _ := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) hc).trans hΛ

private theorem tower_reciprocal_bounds {T β : ℝ} {a b c : ℕ} (hT : 1 ≤ T)
    (hβ : T ^ c ≤ β) (hab : b ≤ a) (hc : 4 * (a + b) ≤ c) :
    (T ^ a)⁻¹ ≤ 1 / T ^ b ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T ^ b) ^ 4 := by
  have hT0 : 0 < T := by linarith
  refine ⟨by simpa only [one_div] using
    inv_anti₀ (pow_pos hT0 b) (pow_le_pow_right₀ hT hab), ?_⟩
  rw [show ((T ^ a)⁻¹ / T ^ b) ^ 4 = (T ^ (4 * (a + b)))⁻¹ by ring]
  exact inv_anti₀ (pow_pos hT0 _) ((pow_le_pow_right₀ hT hc).trans hβ)

/-- Derives the simultaneous cardinality, error, capacity and logarithmic bounds required for the enlarged tower scale. -/
theorem tower_capacity_and_error_estimates {T β Y d fieldConstant : ℝ} {n R a cH aH busemannDistanceIntegrand ClassStatusCoordinate c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hDerivedBoundOrVanishing : 1 ≤ d) (hd : d ≤ T) (hRequiredLowerEstimate : 1 ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (hDigitBaseLowerCapacity : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (hDigitCountMulLogYLe : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * ClassStatusCoordinate + 5) (hClearingFactorBound : aH = a * cH) (hDigitEquivarianceCondition : busemannDistanceIntegrand = aH + a + 200) (hPlaneWeightPointwiseBound : 2 ≤ ClassStatusCoordinate)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * ClassStatusCoordinate))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * fieldConstant * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ busemannDistanceIntegrand ∧
    (50 * fieldConstant * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ busemannDistanceIntegrand ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * ClassStatusCoordinate))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * ClassStatusCoordinate))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hScaleCompareLongRatio := fun k ↦ pow_pos hTargetNonzero k
  have hDenominatorCondition : (0 : ℝ) ≤ d := by linarith
  have hTermwiseComparison : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have ha0 : a ≠ 0 := by omega
  have hAuxiliaryGrowthCondition : T ^ a = T ^ (20 * ClassStatusCoordinate) * T ^ 5 := by rw [ha, pow_add]
  have hRealTermsNonneg : (100 : ℝ) ≤ T ^ (20 * ClassStatusCoordinate) := hT.trans (le_self_pow₀ hSummationOrLowerBound (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    nlinarith
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) hDenominatorCondition
  have hStrongErrorFactorLeTPowFive : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT hTermwiseComparison (by norm_num) hTargetNonzero.le]
    nlinarith
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ T * T * T := by nlinarith
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹ := by
    rw [hAuxiliaryGrowthCondition, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * ClassStatusCoordinate))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * ClassStatusCoordinate))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * ClassStatusCoordinate))⁻¹ :=
          by bound
      _ = (T ^ (20 * ClassStatusCoordinate))⁻¹ := one_mul _
  have hX := mul_nonneg hP0 (inv_nonneg.2 (hScaleCompareLongRatio a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * ClassStatusCoordinate))⁻¹ / 2 ≤ 1 / 10 := by
    have hE := inv_anti₀ (by norm_num) hRealTermsNonneg
    linarith [h4, hX, hE]
  have hStrictNondegeneracy : 0 < β := by linarith
  have hBetaMulScaleGeOne := one_le_mul_of_one_le_of_one_le hβ hSummationOrLowerBound
  have hBetaTimeProductSign : 0 < β * T := by linarith
  have hTimePowLeBetaTimePow := le_mul_of_one_le_left hTargetNonzero.le hβ
  have hG := lift_power_bound hTargetNonzero.le hβ (show 1 ≤ a by omega) hClearingFactorBound
  have hRequiredSideCondition : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos hStrictNondegeneracy (hScaleCompareLongRatio a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    calc Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ Real.log Y :=
          Real.log_le_log (by positivity)
            ((tower_quotient_bound hTargetNonzero.le hβ hG).trans
              ((pow_le_pow_right₀ hBetaMulScaleGeOne (by omega)).trans hDigitBaseLowerCapacity))
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := hDigitCountMulLogYLe
      _ ≤ T ^ 20 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ busemannDistanceIntegrand := by
    intro Q hWeightNonnegative hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ hTargetNonzero.le hTimePowLeBetaTimePow 200)) hG hRequiredSideCondition.le (pow_pos hBetaTimeProductSign _).le
      _ = (β * T) ^ busemannDistanceIntegrand := by rw [← pow_add, hDigitEquivarianceCondition]
                                                    congr 1
                                                    omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * fieldConstant * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * fieldConstant * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          by bound
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (hScaleCompareLongRatio 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * fieldConstant * x ^ 2 * T ^ 20 := by bound
  have hTerminalRelation :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)))
  have hPositiveMargin : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have hAuxiliaryEstimate : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      linarith
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAuxiliaryEstimate (by norm_num)) (hScaleCompareLongRatio 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (hScaleCompareLongRatio 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ hSummationOrLowerBound (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (hScaleCompareLongRatio a)).2 hnum
  have hAuxiliaryNumericBound : (T ^ (20 * ClassStatusCoordinate))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]
    exact inv_anti₀ (hScaleCompareLongRatio _) (pow_le_pow_right₀ hSummationOrLowerBound (by omega))
  exact ⟨h1, h2, h3, h4, h5, hTerminalRelation, (by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * fieldConstant * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)), hPositiveMargin, (by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]
      exact Real.sqrt_sq (hScaleCompareLongRatio 10).le
    have hSecondComparisonInequality := pow_le_pow_left₀ hDenominatorCondition hd 2
    have hPow15LeErrorPower : T ^ 15 ≤ T ^ (20 * ClassStatusCoordinate) := pow_le_pow_right₀ hSummationOrLowerBound (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * ClassStatusCoordinate))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * ClassStatusCoordinate) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (hScaleCompareLongRatio _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSecondComparisonInequality (hScaleCompareLongRatio 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (hScaleCompareLongRatio 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * ClassStatusCoordinate) := by rw [one_mul]
                                                         exact hPow15LeErrorPower), hAuxiliaryNumericBound⟩

open ShuktaAnalysis

/-- Establishes the capacity, error and ratio inequalities for the intermediate digit lift scale. -/
theorem lift_scale_ratio_and_power_bounds {T β Λ : ℝ} {a cH aH c} (hHundredLeTime : 100 ≤ T) (hScalePowLeBeta : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (hClearingFactorBound : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (hProfileCoeffUpperBound : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hTargetNonzero : 0 < T := by linarith
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hTa : T ≤ T ^ a := le_self_pow₀ hSummationOrLowerBound (by omega)
  have hβTa := le_mul_of_one_le_left (show 0 ≤ T ^ a by positivity) hOneLeScale
  have hG := lift_power_bound hTargetNonzero.le hOneLeScale ha hClearingFactorBound
  obtain ⟨h₁, h₄⟩ := tower_reciprocal_bounds hSummationOrLowerBound hScalePowLeBeta ha hProfileCoeffUpperBound
  exact ⟨(hTa.trans hβTa).trans (le_self_pow₀ (by linarith [hTa.trans hβTa]) (by omega)),
    by simpa only [pow_one] using h₁, by simpa only [pow_one] using h₄,
    tower_quotient_pow_bound hSummationOrLowerBound hOneLeScale (by positivity) hG (by omega) hΛ, hG⟩

/-- Verifies the enlarged scale inequalities when its capacity is the maximum of the original capacity and a prescribed power. -/
theorem enlarged_scale_max_capacity_bounds {T β Λ G e : ℝ} {ClassStatusCoordinate busemannDistanceIntegrand c} (hHundredLeTime : 100 ≤ T) (hScalePowLeBeta : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (hOverlatticeDef : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹)
    (hDigitEquivarianceCondition : 20 ≤ busemannDistanceIntegrand) (hc : 20 * (busemannDistanceIntegrand + 20 * ClassStatusCoordinate) ≤ c) (hProfileCoeffUpperBound : 4 * (20 * ClassStatusCoordinate + 20) ≤ c) (hPlaneWeightPointwiseBound : 1 ≤ ClassStatusCoordinate) :
    T ^ 20 ≤ max G ((β * T) ^ busemannDistanceIntegrand) ∧ (T ^ (20 * ClassStatusCoordinate))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * ClassStatusCoordinate))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ busemannDistanceIntegrand) / (T ^ (20 * ClassStatusCoordinate))⁻¹) ^ 20 ≤ Λ := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hTargetNonzero : 0 < T := by linarith
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hBetaMulScaleGeOne : 1 ≤ β * T := by nlinarith
  obtain ⟨h₁, h₄⟩ := tower_reciprocal_bounds hSummationOrLowerBound hScalePowLeBeta
    (show 20 ≤ 20 * ClassStatusCoordinate by omega) hProfileCoeffUpperBound
  refine ⟨le_max_of_le_right ?_, h₁, h₄, ?_⟩
  · exact (pow_le_pow_left₀ hTargetNonzero.le (le_mul_of_one_le_left hTargetNonzero.le hOneLeScale) 20).trans
      (pow_le_pow_right₀ hBetaMulScaleGeOne hDigitEquivarianceCondition)
  · rcases le_total G ((β * T) ^ busemannDistanceIntegrand) with h | h
    · rw [max_eq_right h]
      exact tower_quotient_pow_bound hSummationOrLowerBound hOneLeScale (by positivity) le_rfl hc hΛ
    · rw [max_eq_left h]
      have hG0 := hTargetNonzero.le.trans hG
      exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by linarith) he0 hee) _).trans hOverlatticeDef

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
open scoped BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
open ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Bounds the dimension weighted logarithmic size of the tower modulus product by the twentieth power of the original scale. -/
theorem tower_log_size_le_T_pow_twenty {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c) {M} {T d} (hHundredLeTime : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.rModulus ≤ G.B₀) (log_node_abs_le_sq : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ T ^ 20 := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hBlockLeMaxIndex := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx0 : 0 < G.S * G.u * G.B₀ * G.rModulus :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.tower_base_pos)
      (Nat.pos_of_ne_zero (NeZero.ne G.rModulus))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have hc : ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast (by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [PrimePowerResidueTower.S, PrimePowerResidueTower.M, Nat.sub_zero]
    have h2 := (Nat.le_of_dvd G.tower_base_pos G.prime_power_dvd_base).trans hBlockLeMaxIndex
    have h3 := hQR.trans hBlockLeMaxIndex
    calc G.S * G.u * G.B₀ * G.rModulus = (G.S * G.B₀) * G.u * G.rModulus := by ring
      _ ≤ M * M * M := by rw [h1]
                          gcongr
      _ = M ^ 3 := by ring)
    refine (Real.log_le_log (by exact_mod_cast hx0) hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have hTerminalRelation := mul_le_mul_of_nonneg_left hl hd
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ (2 * T) * (3 * T) := by nlinarith
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr
                        linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)

theorem input_modulus_le_initial {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c) (hn : 1 ≤ G.n) k :
    G.inputModulus k ≤ G.M 0 := by
  simp [PrimePowerResidueTower.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := by bound
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := by simpa
    rw [hm, Nat.add_sub_cancel]
    linarith
  omega

theorem level_modulus_le_initial {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c) k : G.M k ≤ G.M 0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The set of filtrations fixed by the stabilizer of a given random variable and satisfying the replication bound. -/
def replicableFixedSet {Γ} (Z : DigitSampleSpace → Γ) : Set h.W.M.F := {x | IsFixedOverVariable Z x ∧ IsNonpositiveOnFixedPoints x}

/-- The filtrations fixed by a common stabilizer and satisfying the replication bound obey the required closure properties. -/
theorem replicable_fixed_set_closure {Γ} (Z : DigitSampleSpace → Γ) : IsBoxCone (replicableFixedSet h Z) := by
  refine ⟨⟨ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z, DigitCombination.replication_bound_zero⟩, fun c x hx ↦ ⟨DigitFiltrationStabilizerProjection.stabilizer_fixed_smul hx.1 c,
    h.replication_bound_smul_box.2.2 c x hx.2⟩, fun x hx y hy ↦ ⟨DigitFiltrationStabilizerProjection.stabilizer_fixed_box hx.1 hy.1, h.replication_bound_smul_box.2.1 x y hx.2 hy.2⟩⟩

variable {κ : Type} [Fintype κ] {Γ : κ → Type} {conditioningFamily : ∀ k, DigitSampleSpace → Γ k}

namespace IndependentBoxSums

/-- Finite box sums over independent inputs split squared distances and distribute over coordinatewise box sums on the fixed replication loci. -/
theorem dist_sq_and_box_finset_box_of_indep (hX : IsIndependentDigitFamily conditioningFamily) {x x' : κ → h.W.M.F} (hx : ∀ k, IsFixedOverVariable (conditioningFamily k) (x k) ∧ IsNonpositiveOnFixedPoints (x k))
    (hx' : ∀ k, IsFixedOverVariable (conditioningFamily k) (x' k) ∧ IsNonpositiveOnFixedPoints (x' k)) :
    dist (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      finsetBoxFold Finset.univ x ⊞₂ finsetBoxFold Finset.univ x' = finsetBoxFold Finset.univ fun k ↦ x k ⊞₂ x' k := by
  haveI := h.toExt.extended_filtered_system_is_dense
  obtain ⟨-, hd, -, hb⟩ := finset_box_independent_cones (W := h.W) (Z' := fun _ : DigitSampleSpace ↦ ()) hX
    (DigitProbability.indep_const_of_local (Loc.indexedSubspaceProduct hX.1)) (fun k ↦ replicable_fixed_set_closure h (conditioningFamily k))
    (fun k y hy ↦ ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)
  simp_all

end IndependentBoxSums

open IndependentBoxSums

theorem box_finset_boxes_of_indep (hX : IsIndependentDigitFamily conditioningFamily) (a b : κ → h.W.M.F) (ha : ∀ k, IsFixedOverVariable (conditioningFamily k) (a k) ∧ IsNonpositiveOnFixedPoints (a k))
    (hb : ∀ k, IsFixedOverVariable (conditioningFamily k) (b k) ∧ IsNonpositiveOnFixedPoints (b k)) :
    finsetBoxFold Finset.univ a ⊞₂ finsetBoxFold Finset.univ b = finsetBoxFold Finset.univ fun k ↦ a k ⊞₂ b k := (dist_sq_and_box_finset_box_of_indep h hX ha hb).2

theorem dist_sq_finset_box_of_indep (hX : IsIndependentDigitFamily conditioningFamily) (x x' : κ → h.W.M.F) (hx : ∀ k, IsFixedOverVariable (conditioningFamily k) (x k) ∧ IsNonpositiveOnFixedPoints (x k))
    (hx' : ∀ k, IsFixedOverVariable (conditioningFamily k) (x' k) ∧ IsNonpositiveOnFixedPoints (x' k)) :
    dist (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := (dist_sq_and_box_finset_box_of_indep h hX hx hx').1

theorem finset_box_partition_eq_joint {Δ : κ → Type} {V : ∀ k, DigitSampleSpace → Δ k} (hV : IsIndependentDigitFamily V) (hL : ∀ k, Loc (V k)) :
    finsetBoxFold Finset.univ (fun k ↦ kernelPartitionFiltration h.W (V k)) = kernelPartitionFiltration h.W (fun ω k ↦ V k ω) := by
  rw [← spliceConfig_one_eq_partitionFiltration h.W hV hL]
  simp [spliceConfig]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Transports the local points and their integer matrix degree defects on the original prime support. -/
def transportPrimeLocalPoints (ν : h.PrimeLocalPointFamily) (t : LiftedFiltration L → h.W.M.F) (γ : DigitRenamingGroup) : h.PrimeLocalPointFamily where
  supp := ν.supp
  n p := (h.toPlaceEmbedding p).centeredFiltrationLift (γ • t p)
  integerMatrixDegreeDefect p := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope (γ • t p) (γ • t p)).2.1

theorem submodule_realizations_equivariant p (γ : DigitRenamingGroup) (u t : h.W.M.F) :
    (h.toPlaceEmbedding p).b (γ • u) ((h.toPlaceEmbedding p).centeredFiltrationLift (γ • t)) = (h.toPlaceEmbedding p).b u ((h.toPlaceEmbedding p).centeredFiltrationLift t) := by
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, h.ultralimit_projection_equivariant p γ t, h.ultralimit_pairing_equivariant p γ u]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

/-- A positive scaling of a centered filtration yields a local pairing bound in terms of its squared norm, cross pairing, and a quadratic error. -/
theorem b_box_smul_le_pairing_norm {x F} (hx : x.slopeMoment = 0) (hF : F.slopeMoment = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.centeredFiltrationLift (a • F)) ≤
      a * (ρ * radialNorm F ^ 2 + conePairing x F + radialNorm x ^ 2 / (2 * ρ)) := by
  have hxρ : (x ⊞₂ ρ • F).slopeMoment = 0 := by
    simp [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, hx, hF]
  have haM : (a • F).slopeMoment = 0 := by simp [ValuedFiltration.slope_moment_smul, hF]
  have hb := (le_abs_self _).trans (v.abs_busemann_le_norm_mul_dist (x ⊞₂ ρ • F) (v.centeredFiltrationLift (a • F)))
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hxρ,
    center_eq_self_of_slope_moment_zero haM, radial_norm_smul] at hb
  set Y := radialNorm (x ⊞₂ ρ • F)
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hY : Y ^ 2 = radialNorm x ^ 2 + (ρ : ℝ) ^ 2 * radialNorm F ^ 2 + 2 * ρ * conePairing x F := by
    dsimp [Y]
    rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right]
    ring
  have hYoung : Y * radialNorm F ≤ Y ^ 2 / (2 * ρ) + ρ * radialNorm F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * radialNorm F)]
  have heq : Y ^ 2 / (2 * ρ) + ρ * radialNorm F ^ 2 / 2 =
      ρ * radialNorm F ^ 2 + conePairing x F + radialNorm x ^ 2 / (2 * ρ) := by
    rw [hY]
    field_simp
    ring
  rw [← heq]
  linear_combination hb + (a : ℝ) * hYoung

/-- The local pairing between two scalings of a centered filtration is bounded below by the scaling product times its squared radial norm. -/
theorem smul_norm_sq_le_local_pairing {F} (hF : F.slopeMoment = 0) (ρ a : ℝ≥0) :
    a * ρ * radialNorm F ^ 2 ≤ v.b (ρ • F) (v.centeredFiltrationLift (a • F)) := by
  have h := (v.centered_lift_pairing_and_dist_bounds (ρ • F) (a • F)).1
  rw [ValuedFiltration.centered_innerProd_eq_sub_means v.total_valuation_eq_one, cone_pairing_smul_smul, cone_pairing_self, ValuedFiltration.slope_moment_smul, ValuedFiltration.slope_moment_smul, hF] at h
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Coordinate actions move finitely supported filtrations to disjoint support sets while fixing their respective input variables. -/
theorem exists_disjoint_support_moves {Γ Δ} {W₀ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} {I₀ J₀ : Finset RichIndex}
    (hMutIndepW : DependsOn W₀ (I₀ : Set RichIndex)) (hUniformInputOnReplicatedSupport : DependsOn Z (J₀ : Set RichIndex)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : HasFiniteRenamingSupport y) (hf : HasFiniteRenamingSupport f) (hS : HasFiniteRenamingSupport S) :
    ∃ (g g' : DigitRenamingGroup) (I J : Finset RichIndex), Disjoint I J ∧ renameDigits g W₀ = W₀ ∧ renameDigits g' Z = Z ∧
      IsFixedOffCoordinates I (g • y) ∧ IsFixedOffCoordinates I (g • f) ∧ IsFixedOffCoordinates J (g' • S) := by
  classical
  have move {Ξ : Type} {V : DigitSampleSpace → Ξ} (K A B : Finset RichIndex)
      (hAB : Disjoint A B) (hV : DependsOn V (A : Set RichIndex)) :
      ∃ (g : DigitRenamingGroup) (I : Finset RichIndex), Disjoint I B ∧ renameDigits g V = V ∧
        ∀ x : h.W.M.F, IsFixedOffCoordinates K x → IsFixedOffCoordinates I (g • x) := by
    obtain ⟨g, J, hJ, hg⟩ := exists_fresh_digit_block_swap (K \ A) (A ∪ B)
    obtain ⟨hJA, hJB⟩ := Finset.disjoint_union_right.1 (Finset.disjoint_union_right.1 hJ).2
    have hd : Disjoint A (K \ A ∪ J) := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hJA.symm⟩
    refine ⟨g, K ∩ A ∪ J, Finset.disjoint_union_left.2
      ⟨hAB.mono_left Finset.inter_subset_right, hJB⟩,
      DigitFiltrations.Renaming.rename_eq_of_disjoint_support hg.renaming.1 hd.symm hV, ?_⟩
    intro x hx
    exact (hx.mono (show K ⊆ K ∩ A ∪ K \ A by grind)).is_convergent_basis_average hg
      (hd.mono_left Finset.inter_subset_right)
  obtain ⟨Ky, hy⟩ := hy
  obtain ⟨Kf, hf⟩ := hf
  obtain ⟨Ks, hS⟩ := hS
  obtain ⟨g, I, hI, hg, hmove⟩ := move (Ky ∪ Kf) I₀ J₀ hIJ hMutIndepW
  obtain ⟨g', J, hJ, hg', hmove'⟩ := move Ks J₀ I hI.symm hUniformInputOnReplicatedSupport
  exact ⟨g, g', I, J, hJ.symm, hg, hg', hmove _ (hy.mono Finset.subset_union_left),
    hmove _ (hf.mono Finset.subset_union_right), hmove' _ hS⟩

theorem local_place_weight_nonneg p : 0 ≤ h.normalizedPrimeLogWeight p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem abs_slope_sub_le_of_defect_zero p (u u' : h.W.M.F) {n} (hn : (h.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0) :
    |(h.toPlaceEmbedding p).b u n - (h.toPlaceEmbedding p).b u' n| ≤ dist u u' * dist n ShiftedLatticeFiltration.o := by
  have key := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope u u').2.2.2.2 n ShiftedLatticeFiltration.o hn (h.toPlaceEmbedding p).defect_base_pow_eq_zero
  simp [(h.toPlaceEmbedding p).filtration_busemann_slope_at_origin] at key
  exact key.trans (mul_le_mul_of_nonneg_right (ValuedFiltration.centered_dist_le_dist (h.toPlaceEmbedding p).total_valuation_eq_one u u') dist_nonneg)

namespace GridPlacementBounds

open Classical in
/-- A change of filtration increases a weighted local pairing sum by at most the distance bound times the weighted local point radii. -/
theorem weighted_local_pairing_sum_le_dist (ν : h.PrimeLocalPointFamily) s (u u' : h.W.M.F) {D} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u (ν.n p) ≤
      ∑ p ∈ s, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u' (ν.n p) + D * ∑ p ∈ s, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hb := (le_abs_self _).trans (abs_slope_sub_le_of_defect_zero h p u u' (ν.integerMatrixDegreeDefect p))
  have hd := mul_le_mul_of_nonneg_right hD (dist_nonneg (x := ν.n p) (y := ShiftedLatticeFiltration.o))
  have hw := local_place_weight_nonneg h p
  linear_combination h.normalizedPrimeLogWeight p * (hb + hd)

end GridPlacementBounds

theorem rank_bound_of_equivariant_arrow ν u u' :
    |digitBoxSum ν u - digitBoxSum ν u'| ≤ dist u u' * h.weightedLocalPointDistance ν := by
  have h₁ := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν ν.supp u u' le_rfl
  have h₂ := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν ν.supp u' u
    (le_of_eq (dist_comm _ _))
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h₁, sub_le_iff_le_add'.mpr h₂⟩

theorem filtration_bound_of_equivariant_arrow ν : 0 ≤ h.weightedLocalPointDistance ν :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (local_place_weight_nonneg h p) dist_nonneg

/-- The local pairing with a filtration carried by an independent input is nonnegative under the admissibility condition on the local representative. -/
theorem local_pairing_nonneg_of_indep {Γ Δ} {W₀ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hW : Loc W₀) (integerNodeProjectiveConv : Loc Z)
    (hMainAuxIndep : Indep W₀ Z) {S t : h.W.M.F} (hS : IsNonpositiveOnFixedPoints S) (hProjectedIndep : IsFixedOverVariable Z S) (ht : IsNonpositiveOnFixedPoints t) (hLocalRepresentativeFixed : IsFixedOverVariable W₀ t)
    (htP : IsFiniteSupportFiltrationImage h t) p : 0 ≤ (h.toPlaceEmbedding p).b S ((h.toPlaceEmbedding p).centeredFiltrationLift t) := by
  haveI := h.extended_filtered_system_is_dense
  have hc : conePairing S.centerBySlopeMoment t.centerBySlopeMoment = 0 := by
    rw [ValuedFiltration.centered_innerProd_eq_sub_means (h.toPlaceEmbedding p).total_valuation_eq_one, DigitFiltrations.IsNonpositiveOnFixedPoints.slopeMoment hS, cone_pairing_comm, (DigitFiltrations.pairing_eq_zero_of_indep hMainAuxIndep ht hLocalRepresentativeFixed hProjectedIndep)]
    ring
  exact hc ▸ ((h.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds S t).1

/-- A rational filtration admits a finitely generated grid approximation on an enlarged support with controlled distance, defect, and adjusted degree. -/
theorem exists_grid_approx_with_fresh_support {fieldConstant : ℝ} {m0 : ℕ} (hL : UniformDegreeEstimates h fieldConstant m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset RichIndex}
    (hy : h.IsRat y R B) (hI : IsFixedOffCoordinates I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset RichIndex), Disjoint J I₀ ∧ h.IsFinitelyGeneratedFiltration y' ∧ IsBoundedGridFiltration y' δ (fieldConstant * R + 2) ∧
      IsFixedOffCoordinates (I ∪ J) y' ∧ radialNorm (projGloballyFixed y') ≤ 3 * δ ∧ dist y' y ≤ fieldConstant * radialNorm (projGloballyFixed y) + 3 * δ ∧
      h.numberFieldFiltrationDegree y' ≤ B + fieldConstant * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.PrimeLocalPointFamily, h.localPointAdjustedFiltrationDegree ν y' ≤ h.localPointAdjustedFiltrationDegree ν y + fieldConstant * R * Real.log (2 * R / δ) +
        (fieldConstant * radialNorm (projGloballyFixed y) + 3 * δ) * h.weightedLocalPointDistance ν := by
  obtain ⟨y₁, J, shift_scale_tendsto_atTop, hI₁, hr₁, hd₁, hp₁, hFirstGrowthConstantNonneg⟩ := hL.small_invariant_part_approximation y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, hTransportedFinitelyGenerated, hChosenValueIdentity, hwI, hUnitIterateGap, hTransportedMembership⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := fieldConstant * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, shift_scale_tendsto_atTop, hTransportedFinitelyGenerated, hChosenValueIdentity, hwI, ?_, ?_, ?_, ?_⟩
  · have := EntropyProjection.projected_norm_le_add_dist w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    linarith
  · intro ν
    have scalarExtensionGaloisAction := filtration_bound_of_equivariant_arrow h ν
    have hb := rank_bound_of_equivariant_arrow h ν w y₁
    have hDegreeOrRankCondition : h.localPointAdjustedFiltrationDegree ν w = h.numberFieldFiltrationDegree w - digitBoxSum ν w := rfl
    have hNormSqUpper : h.localPointAdjustedFiltrationDegree ν y₁ = h.numberFieldFiltrationDegree y₁ - digitBoxSum ν y₁ := rfl
    have h1 :=
      mul_le_mul_of_nonneg_right hTransportedMembership scalarExtensionGaloisAction
    have h2 :=
      mul_le_mul_of_nonneg_right hd₁ scalarExtensionGaloisAction
    grind

open Classical in
theorem monotoneMajorant {fieldConstant : ℝ} {m0 : ℕ} (hL : UniformDegreeEstimates h fieldConstant m0) ν {P₁ P₂ : Finset (LiftedFiltration L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {BucketPayloadArray y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (hMeshLeRadius : δ ≤ R₁) (hComplementSupported : h.IsFinitelyGeneratedFiltration BucketPayloadArray) (hLeftFiltrationGenerated : h.IsFinitelyGeneratedFiltration y₁) (hOrthogonalConvolutionTerm : h.IsFinitelyGeneratedFiltration f₁) (hCompensatorFirstBoxFinite : h.IsFinitelyGeneratedFiltration (BucketPayloadArray ⊞₂ y₁))
    (hSourceUntagged : IsBoundedGridFiltration BucketPayloadArray δ R₁) (my : IsBoundedGridFiltration y₁ δ R₁) (hFunctionMeasurable : IsBoundedGridFiltration f₁ δ R₁) (mp : IsBoundedGridFiltration (BucketPayloadArray ⊞₂ y₁) δ R₁)
    (hE : h.numberFieldFiltrationDegree BucketPayloadArray - m ≤ h.numberFieldFiltrationDegree ((BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (fieldConstant * R₁ * Real.log (2 * R₁ / δ)) - digitBoxSum ν BucketPayloadArray + h.localPointAdjustedFiltrationDegree ν y₁ +
      ∑ p ∈ P₁, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (BucketPayloadArray ⊞₂ y₁) (ν.n p) +
      (h.numberFieldFiltrationDegree f₁ - ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b ((BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box BucketPayloadArray y₁ δ R₁ hδ hMeshLeRadius hComplementSupported hLeftFiltrationGenerated hSourceUntagged my ν ∅ (by simp)
  have h2 := hL.box (BucketPayloadArray ⊞₂ y₁) f₁ δ R₁ hδ hMeshLeRadius hCompensatorFirstBoxFinite hOrthogonalConvolutionTerm mp hFunctionMeasurable
    (⟨P₂, ν.n, ν.integerMatrixDegreeDefect⟩ : h.PrimeLocalPointFamily) ∅ (by simp)
  simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, digitBoxSum, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow

theorem node_pairing_errors_le_budget {fieldConstant R B B₁ κ} (hc : 100 ≤ fieldConstant) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (hPackingWidthBound : κ ≤ 1) :
    fieldConstant + fieldConstant * (2 * fieldConstant * R + 4) * Real.log (2 * (2 * fieldConstant * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (fieldConstant * (4 * fieldConstant * R + 10) * Real.log (2 * (4 * fieldConstant * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (fieldConstant * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * fieldConstant ^ 3 * R * Real.log (100 * fieldConstant * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < fieldConstant := by linarith
  have hZeroCondition : 0 < R := by linarith
  have hcR : 100 ≤ fieldConstant * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    grind
  rw [hrw (2 * fieldConstant * R + 4), hrw (4 * fieldConstant * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have hSmallErrorBudget : 3 ≤ D := by linarith
  set X := 100 * fieldConstant * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * fieldConstant * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a hFirstConstraint hSecondConstraint
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    bound
  have hScaleCubeLower : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have hFirstWitness : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    calc (1 : ℝ) = Real.log (Real.exp 1) := by simp
      _ ≤ Real.log X := by bound
  obtain ⟨hIntermediateRadiusLogBound, l1⟩ := hbound (2 * fieldConstant * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨hLargestRadiusLogBound, scaled_q_le_row_capacity⟩ := hbound (4 * fieldConstant * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨hBaseRadiusLogBound, code_count_le_two_pow_time⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * fieldConstant * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * fieldConstant * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have hJointUniform : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : fieldConstant ≤ fieldConstant * L ^ 2 := by nlinarith
  have t1 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have hSecondTriangleEstimate : fieldConstant * R * a3 ≤ fieldConstant * R * L ^ 2 :=
    by nlinarith
  have hcc : 100 * (fieldConstant * R) ≤ fieldConstant * (fieldConstant * R) := by simp_all
  have hFirstTriangleEstimate :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, hSecondTriangleEstimate, hFirstTriangleEstimate]

/-- The accumulated grid approximation errors are bounded by ten times the degree constant times the sum of the two tolerances. -/
theorem combined_grid_errors_le {fieldConstant E κ δ : ℝ} (hc : 100 ≤ fieldConstant) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hAuxiliaryParameterBound : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((fieldConstant + 1) * E + 3 * δ) + (fieldConstant * E + 3 * δ) + 2 * ((fieldConstant + 1) * κ + 3 * δ) ≤
      10 * fieldConstant * (E + κ) := by
  nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

namespace GridPlacementBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem clamped_grade_monotone {𝔏} [NormalizedCompleteValuedLattice 𝔏] {y : ValuedFiltration 𝔏} {δ R S : ℝ} (hy : IsBoundedGridFiltration y δ R) (hRS : R ≤ S) :
    IsBoundedGridFiltration y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha ↦ h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

end GridPlacementBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

set_option maxHeartbeats 800000 in
open Classical in
/-- Disjoint finite supports allow grid approximation and placement of a compensator while controlling adjusted degree and the two prime sums. -/
theorem adjusted_degree_bound_disjoint_support {fieldConstant : ℝ} {m0 : ℕ} (hL : UniformDegreeEstimates h fieldConstant m0) {Γ Δ : Type} {W₀ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ}
    (hW : Loc W₀) (integerNodeProjectiveConv : Loc Z) (hMainAuxIndep : Indep W₀ Z) {I₀ J₀ : Finset RichIndex}
    (hMutIndepW : DependsOn W₀ (I₀ : Set RichIndex)) (hUniformInputOnReplicatedSupport : DependsOn Z (J₀ : Set RichIndex)) (hIJ : Disjoint I₀ J₀) (ν : h.PrimeLocalPointFamily) {P₁ P₂ : Finset (LiftedFiltration L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : LiftedFiltration L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (t p))
    (ht : ∀ p ∈ ν.supp, IsNonpositiveOnFixedPoints (t p) ∧ IsFiniteSupportFiltrationImage h (t p) ∧ IsFixedOverVariable W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (hTargetFiltrationCentered : F'.slopeMoment = 0) (hTargetReplicationBound : IsNonpositiveOnFixedPoints F')
    (hTargetFixedByMainInput : IsFixedOverVariable W₀ F') {Λ : ℝ} (hΛ : radialNorm F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : HasFiniteRenamingSupport y) (hMainApproximationDist : dist y ŷ ≤ E)
    (hMainApproxReplicationBound : IsNonpositiveOnFixedPoints ŷ) (hMainApproximationCentered : ŷ.slopeMoment = 0) (hMainApproxFixedByInput : IsFixedOverVariable W₀ ŷ) (hU : h.localPointAdjustedFiltrationDegree ν y ≤ U)
    (hAggregateConstructionBound : IsNonpositiveOnFixedPoints S) (hS0 : S.slopeMoment = 0) (hProjectedIndep : IsFixedOverVariable Z S)
    (hFactorAdmissibility : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ HasFiniteRenamingSupport S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ HasFiniteRenamingSupport f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (hPackingWidthBound : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * fieldConstant ^ 3 * R * Real.log (100 * fieldConstant * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * fieldConstant * (E + κ) * h.weightedLocalPointDistance ν := by
  have adjusted_degree_smul_of_fixed_points (g : DigitRenamingGroup) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y} (hy : h.IsFinitelyGeneratedFiltration y) : h.localPointAdjustedFiltrationDegree ν (g • y) = h.localPointAdjustedFiltrationDegree ν y := by
    have hs : ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (g • y) (ν.n p) =
        ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have key : (h.localSubspaceAction p).actSpacePt g ((h.toPlaceEmbedding p).centeredFiltrationLift (t p)) = (h.toPlaceEmbedding p).centeredFiltrationLift (t p) := by
        rw [← NumberFieldLocalShuktaData.ultralimit_projection_equivariant, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, hg p hp]
      have hb : (h.toPlaceEmbedding p).b (g • y) (ν.n p) = (h.toPlaceEmbedding p).b y (ν.n p) := by
        rw [hn p hp, FilteredSubspaceSystem.smul_eq_act_on_filtration]
        conv_lhs => rw [← key]
        exact NumberFieldLocalShuktaData.ultralimit_pairing_equivariant h p g y _
      simp_all
    have hh : h.numberFieldFiltrationDegree (g • y) = h.numberFieldFiltrationDegree y := h.toExt.filtration_degree_renaming_eq g hy
    unfold NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree
    simp_all
  have invariant_norm_le_add_dist {u v : h.W.M.F} (statusFlagWeight : IsNonpositiveOnFixedPoints v) : radialNorm (projGloballyFixed u) ≤ dist u v := by
    unfold radialNorm
    rw [← ((nonpositive_on_fixed_iff_proj_eq_zero v).mp statusFlagWeight)]
    simpa [projGloballyFixed] using ((CompleteCAT0Space.lipschitzWith_proj_closed_convex ((globally_fixed_is_closed_cone (X := h.W.M.F)).1.is_nonempty_closed_geodesic_convex (globally_fixed_is_closed_cone (X := h.W.M.F)).2)).dist_le_mul u v)
  obtain ⟨S₁, hS₁, hRationalCompensatorFiniteSupport, hAuxScaleLeS⟩ := hFactorAdmissibility
  obtain ⟨f, hf, hff, hShiftedPartitionFixed⟩ := hFa
  have hc := hL.hundred
  have hc0 : 0 ≤ fieldConstant := by linarith
  obtain ⟨δ, hScaleLowerBoundDef⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := by simp
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ := hScaleLowerBoundDef ▸ div_pos hκ hX
  have hGridStepTimesBudget : δ * (10 * (B + B₁ + 3)) = κ := by grind
  have hAuxiliaryParameterBound : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have hGridStepLeBudgetRatio : δ ≤ κ / (B + 3) := by bound
  have hSixGridStepsLe : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]
                                                   nlinarith
  have hcR : R ≤ fieldConstant * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', hActionFixesAuxiliary, hRenamedVariableEq, hMovedFirstSupport, hIf, hMatrixRightInverse⟩ := exists_disjoint_support_moves h hMutIndepW hUniformInputOnReplicatedSupport hIJ hyf hff hRationalCompensatorFiniteSupport
  have hy' : h.IsRat (g • y) R B := hy.actOnFiltration g
  have hf' : h.IsRat (g • f) R B₁ := hf.actOnFiltration g
  have hMovedCompensatorRational : h.IsRat (g' • S₁) R B := hS₁.actOnFiltration g'
  obtain ⟨y₁, firstGridExtraSupport, hFirstExtraSupportDisjoint, hLeftFiltrationGenerated, my, hFirstGridEnlargedSupport, projectiveDenominator, second_degree_le, -, hFirstGridLocalDegreeBound⟩ := exists_grid_approx_with_fresh_support h hL (I₀ := J) hy' hMovedFirstSupport hδ hδ1 hR
  obtain ⟨f₁, supportedStagePairs, hTargetExtraSupportDisjoint, hOrthogonalConvolutionTerm, hFunctionMeasurable, hTargetGridEnlargedSupport, pf, hAugmentedMidpointDistLe, htf, -⟩ := exists_grid_approx_with_fresh_support h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, hInitialCompensatorFinite, hInitialCompensatorGrid, hInitialCompensatorPlacement, hInitialCompensatorDegreeLe, hInitialCompensatorGridAux⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := R + 2) hδ hMovedCompensatorRational.fin hMovedCompensatorRational.range (by linarith) hMatrixRightInverse
  have hSupportDisjointness :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', hFirstExtraSupportDisjoint⟩, hTargetExtraSupportDisjoint⟩
  obtain ⟨BucketPayloadArray, hPlacedCompensatorFinite, hPlacedCompensatorGrid, ⟨refinedBaseLiftPair, hBaseDigitSupport, hLiftedFamilyProp⟩, hGridCompensatorApproxDist, -, hRescaledTermFormula⟩ :=
    hL.stable_box_degree_approximation S₀ (2 * fieldConstant * R + 4) B κ δ J (I ∪ firstGridExtraSupport ∪ supportedStagePairs) hInitialCompensatorFinite (GridPlacementBounds.clamped_grade_monotone hInitialCompensatorGrid (by linarith))
      hInitialCompensatorPlacement (hInitialCompensatorDegreeLe.trans hMovedCompensatorRational.ht) hSupportDisjointness (by linarith) hB hκ hPackingWidthBound hδ hGridStepLeBudgetRatio
  have hFirstGridCombinedSupport : IsFixedOffCoordinates (I ∪ firstGridExtraSupport ∪ supportedStagePairs) y₁ :=
    hFirstGridEnlargedSupport.mono (by grind)
  have hTargetGridCombinedSupport : IsFixedOffCoordinates (I ∪ firstGridExtraSupport ∪ supportedStagePairs) f₁ :=
    hTargetGridEnlargedSupport.mono (by grind)
  have hxI := (fixed_off_is_closed_cone _).1.box _ hFirstGridCombinedSupport _ hTargetGridCombinedSupport
  have fx := h.toExt.pairing_add_inner_le_pairing_box hLeftFiltrationGenerated hOrthogonalConvolutionTerm
  have hParallelToSecondPair : IsBoundedGridFiltration (y₁ ⊞₂ f₁) δ (2 * fieldConstant * R + 4) := by
    have := IsBoundedGridFiltration.box hδ my hFunctionMeasurable
    grind
  have projectiveNumerator : radialNorm (projGloballyFixed (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.invariant_projection_box_smul_rename y₁ f₁ 0 1).2.1]
    linarith [DigitWindowLifts.projection_comparison_le (projGloballyFixed y₁) (projGloballyFixed f₁)]
  have hCompensatorBoxComparison := hRescaledTermFormula (y₁ ⊞₂ f₁) fx hParallelToSecondPair hxI projectiveNumerator
  have hProductEstimate : (BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁ = BucketPayloadArray ⊞₂ (y₁ ⊞₂ f₁) := by
    have := (h.toExt.box_pairing_identities_disjoint_support refinedBaseLiftPair (I ∪ firstGridExtraSupport ∪ supportedStagePairs) hLiftedFamilyProp BucketPayloadArray 0 y₁ f₁ hBaseDigitSupport (fun g _ _ _ ↦ digit_smul_zero g) hFirstGridCombinedSupport hTargetGridCombinedSupport).1
    simp_all
  have hchain := monotoneMajorant h hL ν hdisj hsupp
    (m := fieldConstant + fieldConstant * (2 * fieldConstant * R + 4) * Real.log (2 * (2 * fieldConstant * R + 4) / δ) ^ 2)
    (R₁ := 4 * fieldConstant * R + 10) hδ (by linarith) hPlacedCompensatorFinite hLeftFiltrationGenerated hOrthogonalConvolutionTerm (h.toExt.pairing_add_inner_le_pairing_box hPlacedCompensatorFinite hLeftFiltrationGenerated)
    (GridPlacementBounds.clamped_grade_monotone hPlacedCompensatorGrid (by linarith)) (GridPlacementBounds.clamped_grade_monotone my (by linarith))
    (GridPlacementBounds.clamped_grade_monotone hFunctionMeasurable (by linarith))
    (GridPlacementBounds.clamped_grade_monotone (IsBoundedGridFiltration.box hδ hPlacedCompensatorGrid my) (by linarith)) (by rw [hProductEstimate]
                                                                                                                              linarith)
  have hMovedApproximationEq := hMainApproxFixedByInput g hActionFixesAuxiliary
  have hBaseFixedBySmul := hProjectedIndep g' hRenamedVariableEq
  have hJointlyIndepLAndW : g • (ρ • F') = ρ • F' := by rw [smul_comm, hTargetFixedByMainInput g hActionFixesAuxiliary]
  have hMainRationalDefectLe := (invariant_norm_le_add_dist hMainApproxReplicationBound).trans hMainApproximationDist
  have hMovedMainRationalDefectLe : radialNorm (projGloballyFixed (g • y)) ≤ E := by rw [(global_proj_invariant_under_smul g y).1]
                                                                                     exact hMainRationalDefectLe
  have hNoiseModulusLeOriginalOrAdmissible := hTargetReplicationBound.smul ρ
  have hTargetRationalDefectLe := (invariant_norm_le_add_dist hNoiseModulusLeOriginalOrAdmissible).trans hShiftedPartitionFixed
  have hMovedTargetRationalDefectLe : radialNorm (projGloballyFixed (g • f)) ≤ κ := by rw [(global_proj_invariant_under_smul g f).1]
                                                                                       exact hTargetRationalDefectLe
  have dist_act_fixed (γ : DigitRenamingGroup) (x y : h.W.M.F) (hy : γ • y = y) :
      dist (γ • x) y = dist x y := by
    simpa only [hy] using (_root_.dist_smul γ x y)
  have hCompensatorGridDist : dist BucketPayloadArray S ≤ 2 * κ + 2 * δ := by
    linarith [dist_act_fixed g' S₁ S hBaseFixedBySmul,
      dist_triangle BucketPayloadArray S₀ S, dist_triangle S₀ (g' • S₁) S]
  have hMainGridDist : dist y₁ ŷ ≤ (fieldConstant + 1) * E + 3 * δ := by
    linarith [dist_act_fixed g y ŷ hMovedApproximationEq, dist_triangle y₁ (g • y) ŷ,
      mul_le_mul_of_nonneg_left hMovedMainRationalDefectLe hc0]
  have hTargetGridDist : dist f₁ (ρ • F') ≤ (fieldConstant + 1) * κ + 3 * δ := by
    linarith [dist_act_fixed g f (ρ • F') hJointlyIndepLAndW, dist_triangle f₁ (g • f) (ρ • F'),
      mul_le_mul_of_nonneg_left hMovedTargetRationalDefectLe hc0]
  have hCompensatedFirstGridDist : dist (BucketPayloadArray ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((fieldConstant + 1) * E + 3 * δ) := by
    rw [cone_box_comm ŷ S]
    linarith [dist_box_le_sum_dist BucketPayloadArray y₁ S ŷ]
  have hTripleBoxApproxDist : dist ((BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((fieldConstant + 1) * E + 3 * δ)) + ((fieldConstant + 1) * κ + 3 * δ) := by
    linarith [dist_box_le_sum_dist (BucketPayloadArray ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have hTargetNonzero := filtration_bound_of_equivariant_arrow h ν
  have hT : h.weightedLocalPointDistance ν = (∑ p ∈ P₁, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o) +
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o := by
    rw [NumberFieldLocalShuktaData.weightedLocalPointDistance, hsupp, Finset.sum_union hdisj]
  have hradius (P : Finset (LiftedFiltration L)) :
      0 ≤ ∑ p ∈ P, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (local_place_weight_nonneg h p) dist_nonneg
  have hFirstPrimeRadiusSumNonneg := hradius P₁
  have hAssemblyScalePos := hradius P₂
  have hDiagonalOrDecayFormula :=
    adjusted_degree_smul_of_fixed_points g (fun p hp ↦ (ht p hp).2.2 g hActionFixesAuxiliary) hy.fin
  have hFirstGridAdjustedDegreeLe : h.localPointAdjustedFiltrationDegree ν y₁ ≤ U + fieldConstant * R * Real.log (2 * R / δ) + (fieldConstant * E + 3 * δ) * h.weightedLocalPointDistance ν := by
    have h1 := hFirstGridLocalDegreeBound ν
    have h2 : (fieldConstant * radialNorm (projGloballyFixed (g • y)) + 3 * δ) * h.weightedLocalPointDistance ν ≤ (fieldConstant * E + 3 * δ) * h.weightedLocalPointDistance ν :=
      by bound
    linarith
  have hWitnessFirstCondition : 0 ≤ digitBoxSum ν S := by
    unfold digitBoxSum
    refine Finset.sum_nonneg fun p hp ↦ mul_nonneg (local_place_weight_nonneg h p) ?_
    rw [hn p hp]
    exact local_pairing_nonneg_of_indep h hW integerNodeProjectiveConv hMainAuxIndep hAggregateConstructionBound hProjectedIndep (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have hGridCompensatorPairingLower : digitBoxSum ν S - (2 * κ + 2 * δ) * h.weightedLocalPointDistance ν ≤ digitBoxSum ν BucketPayloadArray :=
    sub_le_iff_le_add.mpr (GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν ν.supp S BucketPayloadArray
      (by rwa [dist_comm]))
  have hP1 := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν P₁ (BucketPayloadArray ⊞₂ y₁) (ŷ ⊞₂ S) hCompensatedFirstGridDist
  have hP2 := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν P₂ ((BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') hTripleBoxApproxDist
  have hGrowthComparison := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν P₂ (ρ • F') f₁ (D := (fieldConstant + 1) * κ + 3 * δ)
    (by rw [dist_comm]
        exact hTargetGridDist)
  have hDepthLogPrimeBudget : ∀ p ∈ P₂, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (a • F') := by
    grind
  have hSecondPrimeBoxPairingUpper : ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (ρ * radialNorm F' ^ 2 + conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (local_place_weight_nonneg h p)
    rw [hDepthLogPrimeBudget p hp]
    exact b_box_smul_le_pairing_norm (h.toPlaceEmbedding p) (by rw [ValuedFiltration.slope_moment_box_add, hMainApproximationCentered, hS0, add_zero]) hTargetFiltrationCentered hρ a
  have hSecondPrimeScaledNormLower : ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * ρ * radialNorm F' ^ 2) ≤
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (local_place_weight_nonneg h p)
    rw [hDepthLogPrimeBudget p hp]
    exact smul_norm_sq_le_local_pairing (h.toPlaceEmbedding p) hTargetFiltrationCentered ρ a
  have hsub : ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (ρ * radialNorm F' ^ 2 + conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * ρ * radialNorm F' ^ 2) =
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hLogHeightProductLe := node_pairing_errors_le_budget hc hR hB hB₁ hκ hPackingWidthBound
  rw [← hScaleLowerBoundDef] at hLogHeightProductLe
  have hBasisCoordinateEstimate := combined_grid_errors_le hc hE hκ hδ.le hAuxiliaryParameterBound
  have hScaleProductEstimate := mul_le_mul_of_nonneg_right hBasisCoordinateEstimate hTargetNonzero
  have hSmallErrorBudget : 0 ≤ ((fieldConstant + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o :=
    by positivity
  rw [hT] at hScaleProductEstimate hGridCompensatorPairingLower hFirstGridAdjustedDegreeLe ⊢
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness {y} (hy : h.IsFinitelyGeneratedFiltration y) : HasFiniteRenamingSupport y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset RichIndex, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact exists_finite_support_of_generated (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, supported_filtration_of_steps fun t ↦ ?_⟩
  have hm : y.step t ∈ Set.range y.step := by simp
  exact RankedSubspaceSystem.generated_subspace_closure_mono (generating_steps_mono_support (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (RankedSubspaceSystem.generated_subspace_mem_closure (hf _ hm))

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open Classical in
/-- The adjusted degree inequality for a compensated filtration with a scaled target extends to independent inputs by transporting their supports. -/
theorem local_degree_bound_of_indep {fieldConstant : ℝ} {m0 : ℕ} (hL : UniformDegreeEstimates h fieldConstant m0) {Γ Δ : Type} {W₀ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ}
    (hW : Loc W₀) (integerNodeProjectiveConv : Loc Z) (hMainAuxIndep : Indep W₀ Z) (ν : h.PrimeLocalPointFamily) {P₁ P₂ : Finset (LiftedFiltration L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : LiftedFiltration L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (t p))
    (ht : ∀ p ∈ ν.supp, IsNonpositiveOnFixedPoints (t p) ∧ IsFiniteSupportFiltrationImage h (t p) ∧ IsFixedOverVariable W₀ (t p))
    {F'} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (hTargetFiltrationCentered : F'.slopeMoment = 0) (hTargetReplicationBound : IsNonpositiveOnFixedPoints F')
    (hTargetFixedByMainInput : IsFixedOverVariable W₀ F') {Λ : ℝ} (hΛ : radialNorm F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : HasFiniteRenamingSupport y) (hMainApproximationDist : dist y ŷ ≤ E)
    (hMainApproxReplicationBound : IsNonpositiveOnFixedPoints ŷ) (hMainApproximationCentered : ŷ.slopeMoment = 0) (hMainApproxFixedByInput : IsFixedOverVariable W₀ ŷ) (hU : h.localPointAdjustedFiltrationDegree ν y ≤ U)
    (hAggregateConstructionBound : IsNonpositiveOnFixedPoints S) (hS0 : S.slopeMoment = 0) (hProjectedIndep : IsFixedOverVariable Z S)
    (hFactorAdmissibility : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ HasFiniteRenamingSupport S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ HasFiniteRenamingSupport f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (hPackingWidthBound : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * fieldConstant ^ 3 * R * Real.log (100 * fieldConstant * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * fieldConstant * (E + κ) * h.weightedLocalPointDistance ν := by
  have adjusted_degree_smul_transport γ {y} (hy : h.IsFinitelyGeneratedFiltration y) : h.localPointAdjustedFiltrationDegree (transportPrimeLocalPoints h ν t γ) (γ • y) = h.localPointAdjustedFiltrationDegree ν y := by
    have hH : h.numberFieldFiltrationDegree (γ • y) = h.numberFieldFiltrationDegree y := h.filtration_degree_renaming_eq γ hy
    have hs : ∑ p ∈ (transportPrimeLocalPoints h ν t γ).supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (γ • y) ((transportPrimeLocalPoints h ν t γ).n p) =
        ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [show (transportPrimeLocalPoints h ν t γ).n p = (h.toPlaceEmbedding p).centeredFiltrationLift (γ • t p) from rfl, hn p hp, submodule_realizations_equivariant h p γ y (t p)]
    grind [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree]
  have local_point_radius_sum_transport (γ : DigitRenamingGroup) : h.weightedLocalPointDistance (transportPrimeLocalPoints h ν t γ) = h.weightedLocalPointDistance ν := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have e : dist ((h.localSubspaceAction p).actSpacePt γ ((h.toPlaceEmbedding p).centeredFiltrationLift (t p))) ShiftedLatticeFiltration.o = dist ((h.toPlaceEmbedding p).centeredFiltrationLift (t p)) ShiftedLatticeFiltration.o := by
      conv_lhs => rw [← (h.localSubspaceAction p).actSpacePt_origin_eq γ]
      exact ((h.localSubspaceAction p).actSpacePt_isometry γ).dist_eq _ _
    rw [show (transportPrimeLocalPoints h ν t γ).n p = (h.toPlaceEmbedding p).centeredFiltrationLift (γ • t p) from rfl, hn p hp, FilteredSubspaceSystem.smul_eq_act_on_filtration,
      h.ultralimit_projection_equivariant p γ (t p)]
    aesop
  obtain ⟨g, I₀, J₀, hIJ, hMutIndepW, hUniformInputOnReplicatedSupport⟩ := StabilizerProjection.exists_disjoint_support_realization hMainAuxIndep
  have hNormPreservation : ∀ x : h.W.M.F, radialNorm (g • x) = radialNorm x := fun x ↦ by
    unfold radialNorm
    conv_lhs => rw [← digit_smul_zero g]
    simp
  have hPrimePointMap : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ HasFiniteRenamingSupport (g • x) := fun hx ↦
    ⟨hx.actOnFiltration g, Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness (hx.actOnFiltration g).fin⟩
  have hSecondPrimeFamilyFormula : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp ↦ by
    rw [hP₂ p hp, smul_comm]
  have move_approx {x : h.W.M.F} {B' : ℝ}
      (hx : ∃ y : h.W.M.F, h.IsRat y R B' ∧ HasFiniteRenamingSupport y ∧ dist y x ≤ κ) :
      ∃ y : h.W.M.F, h.IsRat y R B' ∧ HasFiniteRenamingSupport y ∧ dist y (g • x) ≤ κ := by
    obtain ⟨y, hy, -, hd⟩ := hx
    exact ⟨g • y, (hPrimePointMap hy).1, (hPrimePointMap hy).2, (_root_.dist_smul g y x).trans_le hd⟩
  have key := adjusted_degree_bound_disjoint_support h hL (hW.renameDigits g) (integerNodeProjectiveConv.renameDigits g) (hMainAuxIndep.renameDigits g) hMutIndepW hUniformInputOnReplicatedSupport hIJ (transportPrimeLocalPoints h ν t g)
    hdisj hsupp (fun p ↦ g • t p) (fun p _ ↦ rfl) (by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (smul_realization_eq_realization_move (W := h.W) g hx).symm) hSecondPrimeFamilyFormula ((law_mean_invariant_under_action g F').2.trans hTargetFiltrationCentered) (hTargetReplicationBound.g g)
    (hTargetFixedByMainInput.smul g) ((hNormPreservation F').trans_le hΛ) (hPrimePointMap hy).1 (hPrimePointMap hy).2 ((_root_.dist_smul g y ŷ).trans_le hMainApproximationDist)
    (hMainApproxReplicationBound.g g) ((law_mean_invariant_under_action g ŷ).2.trans hMainApproximationCentered) (hMainApproxFixedByInput.smul g) ((adjusted_degree_smul_transport g hy.fin).trans_le hU)
    (hAggregateConstructionBound.g g) ((law_mean_invariant_under_action g S).2.trans hS0)
    (hProjectedIndep.smul g) (move_approx hFactorAdmissibility) (by
      simpa only [smul_comm g ρ F'] using move_approx hFa) hR hB hB₁ hE hκ hPackingWidthBound hρ
  have e1 : ∀ p ∈ P₁, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (g • ŷ ⊞₂ g • S) ((transportPrimeLocalPoints h ν t g).n p) =
      h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    rw [← smul_box_eq]
    show _ * (h.toPlaceEmbedding p).b (g • (ŷ ⊞₂ S)) ((h.toPlaceEmbedding p).centeredFiltrationLift (g • t p)) = _
    rw [submodule_realizations_equivariant, hn p (by simp_all)]
  have e2 : ∀ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (conePairing (g • ŷ ⊞₂ g • S) (g • F') + radialNorm (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.normalizedPrimeLogWeight p * (a * (conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← smul_box_eq, pairing_smul_eq, hNormPreservation]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, local_point_radius_sum_transport g] at key
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis

/-- The valuation pairing sum on a consecutive grid interval is nonnegative and dominates the exponential span times one minus the mesh. -/
theorem exp_span_le_valuation_pairing_sum (g : IsScaledIntegral) {iA tileEnd : ℕ} (htA : tileEnd ≤ g.K) {a₂} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (tileEnd * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (tileEnd * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (tileEnd * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (g.β * Real.exp (tileEnd * g.η)) a₂ Q ∧
      0 ≤ (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (g.β * Real.exp (tileEnd * g.η)) a₂ Q := by
  let f (i : ℕ) := g.β * Real.exp (i * g.η)
  have hf i : 0 < f i := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hmono : Monotone f := by
    intro i j hij
    dsimp [f]
    have := g.log_step_pos
    have := g.base_scale_pos
    gcongr
  have hclip : 3 * f tileEnd / (Q : ℝ) ≤ f iA :=
    div_le_of_le_mul₀ (Nat.cast_nonneg _) (hf _).le (by simpa only [mul_comm (f iA)] using h3)
  have hpair : (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (f tileEnd) a₂ Q =
      ∑ i ∈ Finset.Ico iA tileEnd, g.η * f i := by
    unfold StepBoxUnion.valuationFiltrationPairingSum
    refine (Finset.sum_subset (s₁ := Finset.Ico iA tileEnd) ?_ ?_).symm.trans (Finset.sum_congr rfl ?_)
    · intro i hi
      have ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hhi.trans_le htA), hclip.trans (hmono hlo)⟩
    · intro i _ hi
      have hnot : ¬ (iA ≤ i ∧ i < tileEnd) := mt Finset.mem_Ico.2 hi
      have ha0 := (hf tileEnd).le.trans ha
      simp [IsScaledIntegral.intervalBlockBox, hnot, min_eq_left ha0]
    · intro i hi
      have ht := Finset.mem_Ico.1 hi
      have hi' : f i ≤ a₂ := (hmono ht.2.le).trans ha
      simpa only [IsScaledIntegral.intervalBlockBox, if_pos ht, NNReal.coe_one, Nat.cast_one, mul_one, one_mul]
        using congrArg (g.η * ·) (min_eq_left hi')
  change (1 - g.η) * (f tileEnd - f iA) ≤
      (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (f tileEnd) a₂ Q ∧ _
  rw [hpair]
  refine ⟨?_, Finset.sum_nonneg fun i _ ↦ mul_nonneg g.log_step_pos.le (hf i).le⟩
  rcases le_total iA tileEnd with h | h
  · have hcoef : (1 - g.η) * (Real.exp g.η - 1) ≤ g.η := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-g.η)) (Real.exp_pos g.η).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
      linarith
    simp_rw [f, Real.exp_nat_mul, ← mul_assoc, ← Finset.mul_sum, ← mul_sub]
    rw [← geom_sum_Ico_mul _ h]
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico iA tileEnd, (Real.exp g.η) ^ i := by positivity
    have hβ := g.base_scale_pos
    linear_combination g.β * (∑ i ∈ Finset.Ico iA tileEnd, (Real.exp g.η) ^ i) * hcoef
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    have hη := g.log_step_le_one_fiftieth
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.2 (hmono h))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.LargePrimeCostBounds

set_option maxHeartbeats 800000 in
theorem node_pairing_errors_le_budget {T β N R G' windowUpperNNReal IndicatorTermIndex B₁ B₂ fieldConstant} {c c₁ cChain k : ℕ}
    (hT : 2 ≤ T) (data_const_le_T : 1 ≤ fieldConstant) (hAnalyticConstantLeT : fieldConstant ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (hRadiusPowLeBeta : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (hInitialCapacityGeOne : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (hLocalBoundCondition : cChain ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (cChain + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (hDigitRemainderBudgetNonneg : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (hTargetBudgetNonneg : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (hWindowRadiusGeOne : 1 ≤ windowUpperNNReal) (hRs : windowUpperNNReal ≤ (N * R * T ^ 20) ^ cChain + (T ^ k) ^ (c₁ + 110)) (hChosenBoundNonneg : 0 ≤ IndicatorTermIndex)
    (hBs : IndicatorTermIndex ≤ N * G' + (N * R * T ^ 20) ^ cChain + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ cChain + 2 * B₁ + B₂ +
        100 * fieldConstant * windowUpperNNReal * Real.log (100 * windowUpperNNReal / ((T ^ k) ^ 20)⁻¹) +
        100 * fieldConstant ^ 3 * (22 * windowUpperNNReal + 56) * Real.log (100 * fieldConstant * (22 * windowUpperNNReal + 56) *
          (2 * IndicatorTermIndex + 2 * B₁ + 100 * fieldConstant * windowUpperNNReal * Real.log (100 * windowUpperNNReal / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  have hβ₁ := (one_le_pow₀ hT₁).trans hβ
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ₁
  let M := (k + 2) * (c₁ + 2)
  have hMk : k + 2 ≤ M := by dsimp [M]; nlinarith
  have hM₁ : 1 ≤ M := by omega
  set g := T ^ M * R with hg
  have hg₁ : 1 ≤ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT₁) hR
  have hg₀ : 0 ≤ g := by linarith
  have hTg {j : ℕ} (hj : j ≤ M) : T ^ j ≤ g :=
    (pow_le_pow_right₀ hT₁ hj).trans (le_mul_of_one_le_right (by positivity) hR)
  have hg100 : 100 ≤ g := by
    have h := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 7).trans (hTg (by omega))
    norm_num at h ⊢
    linarith
  have hRg : R ≤ g := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hT₁)
  have hT' : T ≤ g := by simpa using hTg (j := 1) (by omega)
  have hfc : fieldConstant ≤ g :=
    (le_self_pow₀ data_const_le_T (by decide : (10 : ℕ) ≠ 0)).trans (hAnalyticConstantLeT.trans hT')
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    rw [← pow_mul] at hN
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hT (show 0 ≤ T ^ (20 * c₁) by positivity)
    nlinarith [one_le_pow₀ (n := 20 * c₁) hT₁]
  have hNg := hN'.trans (hTg (by omega))
  have h20 : T ^ 20 ≤ g := hTg (by omega)
  have hradius : N * R * T ^ 20 ≤ g ^ 3 := by
    calc _ ≤ g * g * g := by gcongr
      _ = _ := by ring
  have hchain : (N * R * T ^ 20) ^ cChain ≤ g ^ (3 * cChain) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hradius _
  have hbudget : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
    have hNK : N * T ^ k ≤ T ^ ((k + 2) * 2) := by
      calc _ ≤ T ^ (20 * c₁ + 1) * T ^ k := by gcongr
        _ = T ^ (20 * c₁ + 1 + k) := by rw [pow_add T (20 * c₁ + 1) k]
        _ ≤ _ := pow_le_pow_right₀ hT₁ (by omega)
    calc _ ≤ (T ^ ((k + 2) * 2)) ^ (c₁ + 2) := by gcongr
      _ = (T ^ M) ^ 2 := by dsimp [M]; ring
      _ ≤ _ := by gcongr; exact hTg le_rfl
  have hW' : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
    calc _ = T ^ (k * (c₁ + 110)) := by rw [pow_mul]
      _ ≤ T ^ (M * 3) := by
        dsimp [M]
        exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.mul_le_mul_left k hc₁])
      _ ≤ _ := by rw [pow_mul]; gcongr; exact hTg le_rfl
  set S := g ^ (3 * cChain + 4)
  have hSg : g ≤ S := le_self_pow₀ hg₁ (by omega)
  have hS100 := hg100.trans hSg
  have hS₁ : 1 ≤ S := by linarith
  have hS₀ : 0 ≤ S := by linarith
  have hW : windowUpperNNReal ≤ S := by
    have hpow₁ := pow_le_pow_right₀ hg₁ (show 3 * cChain ≤ 3 * cChain + 3 by omega)
    have hpow₂ := pow_le_pow_right₀ hg₁ (show 3 ≤ 3 * cChain + 3 by omega)
    dsimp [S]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ g by linarith)
      (show 0 ≤ g ^ (3 * cChain + 3) by positivity)]
  have hLg : (T ^ k) ^ 20 ≤ g ^ 20 := by gcongr; exact hTg (by omega)
  have hL : (T ^ k) ^ 20 ≤ S ^ 5 := by
    refine hLg.trans ?_
    dsimp [S]
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg₁ (by omega)
  have hL₁ : 1 ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ hT₁)
  set Z := β * G'
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hβ₁ hInitialCapacityGeOne
  have hlogZ := hG'.trans h20
  have hlogZ₀ := Real.log_nonneg hZ
  have hfirst : 2 * (N * R * T ^ 20 * Real.log Z) ^ cChain ≤ S ^ 10 := by
    calc _ ≤ g * (g ^ 3 * g) ^ cChain := by gcongr <;> linarith
      _ = g ^ (4 * cChain + 1) := by ring
      _ ≤ S ^ 10 := by dsimp [S]; rw [← pow_mul]; exact pow_le_pow_right₀ hg₁ (by omega)
  have herrors : 2 * B₁ + B₂ ≤ S ^ 10 := by
    have h := (pow_le_pow_right₀ hg₁ (show 3 ≤ (3 * cChain + 4) * 10 by omega))
    rw [pow_mul] at h
    have h₃ : 2 * B₁ + B₂ ≤ g ^ 3 := by
      nlinarith [hB₁.trans hbudget, hB₂.trans hbudget,
        mul_le_mul_of_nonneg_right (show 3 ≤ g by linarith) (sq_nonneg g)]
    exact h₃.trans h
  have hbase {j : ℕ} (hj : j ≤ 3 * cChain + 4) : g ^ j ≤ S := pow_le_pow_right₀ hg₁ hj
  have hSs : S ≤ S ^ 10 := le_self_pow₀ hS₁ (by decide)
  set L := Real.log (100 * windowUpperNNReal * (T ^ k) ^ 20)
  have harg : 1 ≤ 100 * windowUpperNNReal * (T ^ k) ^ 20 := by bound
  have hL₀ : 0 ≤ L := Real.log_nonneg harg
  have hLs : L ≤ S ^ 7 := by
    calc _ ≤ 100 * windowUpperNNReal * (T ^ k) ^ 20 := Real.log_le_self (by linarith)
      _ ≤ S * S * S ^ 5 := by gcongr
      _ = _ := by ring
  have hfS := hfc.trans hSg
  set C := 100 * fieldConstant * windowUpperNNReal * L
  have hC₀ : 0 ≤ C := by positivity
  have hC : C ≤ S ^ 10 := by
    calc 100 * fieldConstant * windowUpperNNReal * L ≤ S * S * S * S ^ 7 := by gcongr
      _ = _ := by ring
  set U := S ^ 10 * Z
  have hSU : S ^ 10 ≤ U := le_mul_of_one_le_right (by positivity) hZ
  have hU : 1 ≤ U := (one_le_pow₀ hS₁).trans hSU
  have hgU := hSg.trans hSs
  have hInd : IndicatorTermIndex ≤ 3 * U := by
    have hGZ : G' ≤ Z := le_mul_of_one_le_left (by linarith) hβ₁
    have hβZ : β ≤ Z := le_mul_of_one_le_right hβ₀.le hInitialCapacityGeOne
    have hPk : (T ^ k) ^ c₁ ≤ g := by
      rw [← pow_mul]
      apply hTg
      dsimp [M]
      nlinarith
    have h₁ : N * G' ≤ U := mul_le_mul (hNg.trans hgU) hGZ (by linarith) (by positivity)
    have h₂ : β * (T ^ k) ^ c₁ ≤ U := by
      rw [mul_comm]
      exact mul_le_mul (hPk.trans hgU) hβZ hβ₀.le (by positivity)
    have h₃ := hchain.trans ((hbase (by omega)).trans (hSs.trans hSU))
    linarith
  set I := 2 * IndicatorTermIndex + 2 * B₁ + C + B₂ + 3
  have hI₁ : 1 ≤ I := by dsimp [I]; linarith
  have hI : I ≤ S ^ 11 * Z := by
    have h : I ≤ 11 * U := by dsimp [I]; linarith [herrors.trans hSU, hC.trans hSU]
    calc _ ≤ 11 * U := h
      _ ≤ S * U := by gcongr; linarith
      _ = _ := by dsimp [U]; ring
  have hRₛ : 22 * windowUpperNNReal + 56 ≤ S ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 100 ≤ S from hS100) hS₀]
  set Y := 100 * fieldConstant * (22 * windowUpperNNReal + 56) * I * (T ^ k) ^ 20
  have hY₁ : 1 ≤ Y := by bound
  have hY : Y ≤ S ^ 20 * Z := by
    calc 100 * fieldConstant * (22 * windowUpperNNReal + 56) * I * (T ^ k) ^ 20
        ≤ S * S * S ^ 2 * (S ^ 11 * Z) * S ^ 5 := by gcongr
      _ = _ := by ring
  have hlogY : Real.log Y ≤ S ^ 2 := by
    refine (Real.log_le_log (by linarith) hY).trans ?_
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    norm_num
    linarith only [Real.log_le_self hS₀, hlogZ, hSg, hS₀,
      mul_le_mul_of_nonneg_right hS100 hS₀]
  have hlY₀ := Real.log_nonneg hY₁
  have hlast : 100 * fieldConstant ^ 3 * (22 * windowUpperNNReal + 56) * Real.log Y ^ 2 ≤ S ^ 10 := by
    calc _ ≤ S * S ^ 3 * S ^ 2 * (S ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  let j := 11 * (3 * cChain + 4)
  have hc' : (M + 1) * j ≤ c := by
    have h : 1000 * (cChain + 2) * M ≤ c := by simpa [M, mul_assoc] using hc
    calc _ ≤ (2 * M) * j := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * j) * M := by ring
      _ ≤ _ := (Nat.mul_le_mul_right M (by dsimp [j]; omega)).trans h
  have hc₀ : c ≠ 0 := ((Nat.mul_pos (by omega) (show 0 < j by dsimp [j]; omega)).trans_le hc').ne'
  have hfin : S ^ 11 ≤ β := by
    apply (pow_le_pow_iff_left₀ (by positivity) hβ₀.le hc₀).1
    calc (S ^ 11) ^ c = (T ^ c) ^ (M * j) * (R ^ c) ^ j := by dsimp [S, j]; rw [hg]; ring
      _ ≤ β ^ (M * j) * β ^ j := by gcongr
      _ = β ^ ((M + 1) * j) := by ring
      _ ≤ _ := pow_le_pow_right₀ hβ₁ hc'
  have hsum : 4 * S ^ 10 ≤ S ^ 11 := by
    rw [pow_succ' S 10]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hβN := le_mul_of_one_le_left hβ₀.le hN1
  linarith only [hfirst, herrors, hC, hlast, hsum, hfin, hβN]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.LargePrimeCostBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.WeightedGridErrorBounds

/-- Grid and approximation errors multiplied by a local point radius bound fit within a weighted prime budget with an inverse cubic scale term. -/
theorem weighted_grid_error_le_prime_budget {ι : Type} S (wt hScaledPrimeConv : ι → ℝ) {T β N z ε fieldConstant rowPolynomialPreimage E₀ hFinitePointOrScalarParameter} {k}
    (hT : 2 ≤ T) (data_const_le_T : 1 ≤ fieldConstant) (hAnalyticConstantLeT : fieldConstant ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (hDigitFamilyCardGeOne : 1 ≤ hFinitePointOrScalarParameter) (hNormNonneg : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (hMappedStepMeasurable : ∀ p ∈ S, 0 ≤ hScaledPrimeConv p)
    (hBoxErrorNonneg : 0 ≤ E₀) (hAuxiliaryUniform : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (hFinitePointOrScalarParameter * N)) (hWeightedPointRadiusNonneg : 0 ≤ rowPolynomialPreimage)
    (hProximityUpperBound : rowPolynomialPreimage ≤ ∑ p ∈ S, wt p * (min (hScaledPrimeConv p) (β * T) * Real.sqrt (hFinitePointOrScalarParameter * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * rowPolynomialPreimage + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + 1 / T ^ 20) * Real.sqrt (hFinitePointOrScalarParameter * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * rowPolynomialPreimage ≤
      N * ∑ p ∈ S, wt p * (hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * Real.sqrt z + β / T ^ 3)) := by
  have hTargetNonzero : 0 < T := by linarith
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hUniformConstantNonneg : 0 ≤ fieldConstant := by linarith
  have hFieldConstantSqLeT := (pow_le_pow_right₀ data_const_le_T (by norm_num : 2 ≤ 10)).trans hAnalyticConstantLeT
  have hDegreeConstantLeBaseScale : fieldConstant ≤ T := by
    nlinarith
  have hnN : 1 ≤ hFinitePointOrScalarParameter * N := by nlinarith
  have hMagnitudeNonneg : 0 ≤ hFinitePointOrScalarParameter * N := by linarith
  have hFirstConstraint : 1 ≤ Real.sqrt (hFinitePointOrScalarParameter * N) := by
    simp_all
  have hSecondConstraint := Real.sq_sqrt hMagnitudeNonneg
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have hScaleComparisonBound : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hTargetNonzero.le
  have hsq := Real.sqrt_mul hMagnitudeNonneg z
  rw [hsq] at hProximityUpperBound
  rw [one_div]
  have hTPowKPos := pow_le_pow_right₀ hSummationOrLowerBound hk
  have hPoweredScaleGeOne : 1 ≤ T ^ k := one_le_pow₀ hSummationOrLowerBound
  have hNormalizationFactorCondition : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) hTPowKPos 5
  have hFifthPowerLeTwentieth : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ hPoweredScaleGeOne (by norm_num)
  have hScaledBetaLtFloorSucc := inv_anti₀ (by positivity) hNormalizationFactorCondition
  have hInvTwentiethLeInvFifth := inv_anti₀ (by positivity) hFifthPowerLeTwentieth
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have total_error_nonneg : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (hFinitePointOrScalarParameter * N) with hBaseTermDef
  set s := Real.sqrt z with hQuotientOrIndexSetDef
  set u := (T ^ 20)⁻¹ with hNormParameterDef
  set F := ((T ^ k) ^ 5)⁻¹ with lossFactorDef
  set δ := ((T ^ k) ^ 20)⁻¹ with hDeltaEq
  have ha0 : 0 ≤ a := by linarith
  have hLogFourLowerBound : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have h : 430 * T ^ 6 ≤ T ^ 20 := by
      calc _ ≤ T ^ 14 * T ^ 6 := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right h hu0.le).trans_eq hu1
  set A := 340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F
  have hA : 0 ≤ A := by positivity
  have hX : A ≤ 430 * T * u := by
    have e₁ := mul_le_mul hDegreeConstantLeBaseScale (hInvTwentiethLeInvFifth.trans hScaledBetaLtFloorSucc)
      total_error_nonneg hTargetNonzero.le
    have e₂ := mul_le_mul_of_nonneg_right hFieldConstantSqLeT hu0.le
    have e₃ := mul_le_mul hDegreeConstantLeBaseScale hScaledBetaLtFloorSucc hF0 hTargetNonzero.le
    dsimp [A]
    linarith
  have hCube : A * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    linear_combination T ^ 5 * hX + key
  let C := 30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ)
  let m p := min (hScaledPrimeConv p) (β * T)
  have hm p hp : 0 ≤ m p := le_min (hMappedStepMeasurable p hp) (mul_nonneg hβ hTargetNonzero.le)
  have hC : C ≤ (80 * fieldConstant ^ 2 * ε + A) * a := by
    dsimp [A, C]
    linear_combination 10 * fieldConstant * hAuxiliaryUniform +
      30 * δ * data_const_le_T + 340 * fieldConstant * δ * hFirstConstraint
  have term p (hp : p ∈ S) :
      C * (m p * (a * s)) ≤ N * (hFinitePointOrScalarParameter *
        (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s + β / T ^ 3)) := by
    have hm0 := hm p hp
    have hm' : m p ≤ hScaledPrimeConv p := min_le_left ..
    have hmT : m p ≤ β * T := min_le_right ..
    have hms : m p * s ≤ β * T ^ 2 := by
      calc _ ≤ (β * T) * T := by gcongr
        _ = _ := by ring
    have hE : A * (m p * s) ≤ β / T ^ 3 := by
      calc _ ≤ A * (β * T ^ 2) := by gcongr
        _ = β * (A * T ^ 2) := by ring
        _ ≤ β * (1 / T ^ 3) := by gcongr
        _ = _ := by ring
    have hEq : a ^ 2 = hFinitePointOrScalarParameter * N := hSecondConstraint
    linear_combination (norm := (ring_nf <;> norm_num)) (m p * (a * s)) * hC +
      (80 * fieldConstant ^ 2 * ε * (hFinitePointOrScalarParameter * N) * s) * hm' +
      (hFinitePointOrScalarParameter * N) * hE +
      ((80 * fieldConstant ^ 2 * ε + A) * (m p * s)) * hEq
  rw [show 30 * δ * rowPolynomialPreimage +
    10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ) * rowPolynomialPreimage =
    C * rowPolynomialPreimage by dsimp [C]; ring]
  have hC0 : 0 ≤ C := by positivity
  refine (mul_le_mul_of_nonneg_left hProximityUpperBound hC0).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ by
    have := hwt p hp
    linear_combination wt p * term p hp

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.WeightedGridErrorBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

/-- Constructs a mesh and two grid indices with exponential values near the reference prime and at a controlled larger scale. -/
theorem exists_scaled_exp_window_near_prime c c' {u T : ℝ} (hu : 200 ≤ u) (hT : 50 * u ^ (c' + 1) ≤ T) {q₀ : ℕ}
    (hq : u ^ (c + c' + 4) ≤ q₀) :
    ∃ (η : ℝ) (Lp K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧ T⁻¹ ≤ η ∧
      q₀ * (1 - 6 / u) ≤ Real.exp (Lp * η) ∧ Real.exp (Lp * η) ≤ q₀ * (1 - 4 / u) ∧
      Real.exp (Lp * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ Lp * η + 7 / u ∧
      u ^ c' ≤ Real.exp (Lp * η) ∧ 2 ≤ Real.exp (Lp * η) ∧ K ≤ 2 * Lp ∧
      4 * u ^ (c + 2) * Real.exp (Lp * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ 8 * u ^ (c + 2) * q₀ ∧ (K : ℝ) ≤ 100 * u ^ (c' + 1) * Real.log q₀ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hui : u⁻¹ ≤ (200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu
  have hi0 : 0 ≤ u⁻¹ := by positivity
  set P := u ^ (c' + 1)
  set η := (50 * P)⁻¹
  have hP : u ≤ P := le_self_pow₀ hu1 (by omega)
  have hP' : u ^ c' ≤ P := pow_le_pow_right₀ hu1 (by omega)
  have hη : 0 < η := by positivity
  have hηu : η ≤ u⁻¹ := by bound
  have hη50 : η ≤ 1 / 50 := by norm_num [one_div] <;> bound
  have hηlog : 2 * η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hqP : P ≤ (q₀ : ℝ) := (pow_le_pow_right₀ hu1 (by omega)).trans hq
  have hq0 : 0 < (q₀ : ℝ) := by linarith
  let s := 1 - 4 / u
  have hs : 1 / 2 ≤ s := by dsimp [s]; rw [div_eq_mul_inv (4 : ℝ)]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith [show 0 ≤ 4 / u by positivity]
  have hs0 : 0 < s := by linarith
  have hqs := mul_pos hq0 hs0
  let v := Real.log (q₀ * s)
  have hv : 0 ≤ v := Real.log_nonneg (by nlinarith)
  have hlq : v ≤ Real.log q₀ := Real.log_le_log hqs (mul_le_of_le_one_right hq0.le hs1)
  have ev : Real.exp v = q₀ * s := Real.exp_log hqs
  have bracket (x : ℝ) (hx : 0 ≤ x) : ∃ i : ℕ, i * η ≤ x ∧ x < i * η + η := by
    refine ⟨⌊x / η⌋₊, (le_div_iff₀ hη).1 (Nat.floor_le (by positivity)), ?_⟩
    simpa only [add_mul, one_mul] using (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one (x / η))
  obtain ⟨Lp, hL₁, hL₂⟩ := bracket v hv
  have hExpL : Real.exp (Lp * η) ≤ q₀ * s := ev ▸ Real.exp_le_exp.2 hL₁
  have hExpL' : (q₀ : ℝ) * (1 - 6 / u) ≤ Real.exp (Lp * η) := by
    have h₁ : (1 - 6 / u) ≤ s * (1 - η) := by
      rw [mul_sub, mul_one, div_eq_mul_inv]
      have := mul_le_of_le_one_left hη.le hs1
      dsimp [s] at *
      rw [div_eq_mul_inv (4 : ℝ) u] at *
      linarith
    have h₂ := Real.exp_le_exp.2 (show v + -η ≤ Lp * η by linarith)
    rw [Real.exp_add, ev] at h₂
    calc (q₀ : ℝ) * (1 - 6 / u) ≤ q₀ * (s * (1 - η)) := by gcongr
      _ ≤ q₀ * s * Real.exp (-η) := by
        rw [← mul_assoc]
        gcongr
        linarith [Real.add_one_le_exp (-η)]
      _ ≤ _ := h₂
  have hHalf : (q₀ : ℝ) / 2 ≤ Real.exp (Lp * η) := by
    have h : (1 : ℝ) / 2 ≤ 1 - 6 / u := by rw [div_eq_mul_inv (6 : ℝ)]; linarith
    linarith [mul_le_mul_of_nonneg_left h hq0.le]
  let g := 4 * u ^ (c + 2)
  have hg : 1 ≤ g := by dsimp [g]; linarith [one_le_pow₀ (n := c + 2) hu1]
  let w := Real.log g
  have ew : Real.exp w = g := Real.exp_log (by linarith)
  obtain ⟨j, hj₁, hj₂⟩ := bracket w (Real.log_nonneg hg)
  let J := j + 1
  have hJ₁ : w ≤ J * η := by dsimp [J]; push_cast; linarith
  have hJ₂ : J * η ≤ w + η := by dsimp [J]; push_cast; linarith
  have hwv : w + Real.log 2 ≤ v := by
    rw [show w + Real.log 2 = Real.log (g * 2) from (Real.log_mul (by linarith) (by norm_num)).symm]
    have hpow := (pow_le_pow_right₀ hu1 (show c + 3 ≤ c + c' + 4 by omega)).trans hq
    rw [show c + 3 = c + 2 + 1 by omega, pow_succ] at hpow
    have := mul_le_mul_of_nonneg_right (show 16 ≤ u by linarith) (show 0 ≤ u ^ (c + 2) by positivity)
    exact Real.log_le_log (by positivity) (by dsimp [g]; nlinarith [mul_le_mul_of_nonneg_left hs hq0.le])
  have hJL : J ≤ Lp := by
    exact_mod_cast (le_of_mul_le_mul_right (show (J : ℝ) * η ≤ Lp * η by linarith) hη)
  let K := Lp + J
  have hK : (K : ℝ) * η = Lp * η + J * η := by dsimp [K]; push_cast; ring
  have hlog : Real.log q₀ ≤ Lp * η + 7 / u := by
    have hsi : s⁻¹ ≤ 1 + 6 * u⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hs0]
      dsimp [s]
      rw [div_eq_mul_inv (4 : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_right hui hi0]
    have hls := Real.one_sub_inv_le_log_of_pos hs0
    have hv' : v = Real.log q₀ + Real.log s := Real.log_mul hq0.ne' hs0.ne'
    rw [div_eq_mul_inv]
    linarith
  refine ⟨η, Lp, K, hη, hη50, by bound, hηu, by bound, hExpL', hExpL, ?_, hlog, ?_, ?_,
    by dsimp [K]; omega, ?_, ?_, ?_⟩
  · refine hExpL.trans (mul_le_mul_of_nonneg_left ?_ hq0.le)
    dsimp [s]
    rw [one_div, div_eq_mul_inv]
    linarith [show T⁻¹ ≤ η by bound]
  · rw [show P = u ^ c' * u from pow_succ u c'] at hqP
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ u by linarith) (show 0 ≤ u ^ c' by positivity)]
  · linarith [hP.trans hqP]
  · rw [hK, Real.exp_add]
    exact mul_comm g _ ▸ mul_le_mul_of_nonneg_left (ew ▸ Real.exp_le_exp.2 hJ₁) (Real.exp_pos _).le
  · have he₂ : Real.exp η ≤ 2 := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      exact Real.exp_le_exp.2 (by linarith)
    have h := Real.exp_le_exp.2 (show K * η ≤ v + w + η by linarith)
    rw [Real.exp_add, Real.exp_add, ev, ew] at h
    calc _ ≤ q₀ * s * g * Real.exp η := h
      _ ≤ q₀ * g * 2 := by gcongr <;> exact mul_le_of_le_one_right hq0.le hs1
      _ = _ := by dsimp [g]; ring
  · have hLp : (Lp : ℝ) ≤ 50 * P * v := by
      have hmul := (le_div_iff₀ hη).2 hL₁
      simpa only [η, div_inv_eq_mul, mul_comm v] using hmul
    have hK₂ : (K : ℝ) ≤ 2 * Lp := by exact_mod_cast (show K ≤ 2 * Lp by dsimp [K]; omega)
    linarith [mul_le_mul_of_nonneg_left hlq (show 0 ≤ 100 * P by positivity)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FiniteSubproductSelection

/-- From a finite product of nonnegative factors bounded by a common factor, a subproduct reaches a target with at most that multiplicative overshoot. -/
theorem exists_subset_prod_between {α} [DecidableEq α] (f : α → ℝ) B X (hB : 1 ≤ B)
    (hX : 1 ≤ X) s (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ B) (h : X ≤ ∏ a ∈ s, f a) :
    ∃ t ⊆ s, X ≤ ∏ a ∈ t, f a ∧ ∏ a ∈ t, f a ≤ B * X := by
  induction s using Finset.induction_on with
  | empty =>
    grind
  | insert a s ha ih =>
    have hf' := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    by_cases hs : X ≤ ∏ b ∈ s, f b
    · grind
    · refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FiniteSubproductSelection

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis.Field

/-- A sufficiently large quadrupling window contains discriminant coprime primes whose product reaches a prescribed target with a controlled multiplicative overshoot. -/
theorem exists_coprime_prime_prod_quad_window (L : Type) [Field L] [NumberField L] :
    ∃ Z₀ : ℝ, ∀ Z X : ℝ, Z₀ ≤ Z → 1 ≤ X → Real.log X ≤ Z →
      ∃ Qs : Finset Nat.Primes, (∀ Q ∈ Qs, IsDiscriminantCoprimePrime L Q ∧ Z < (Q : ℝ) ∧ (Q : ℝ) ≤ 4 * Z) ∧
        X ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ∧ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ 4 * Z * X := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 eventually_le_theta_quad_sub_theta
  refine ⟨max a (max ((NumberField.discr L).natAbs : ℝ) 1), ?_⟩
  intro Z X integerNodeProjectiveConv hX log_node_abs_le_sq
  have hSlopeAnalytic := le_of_max_le_left integerNodeProjectiveConv
  have hFirstLowerBound := (le_max_right _ _).trans ((le_max_right _ _).trans integerNodeProjectiveConv)
  have hFirstInputUniform : 0 ≤ Z := by linarith
  set s : Finset Nat.Primes := (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime with hQuotientOrIndexSetDef
  have hmem : ∀ Q ∈ s, Z < ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ 4 * Z := by
    intro Q hQ
    have hQ' := Finset.mem_Ioc.1 (Finset.mem_subtype.1 (hQuotientOrIndexSetDef ▸ hQ :
      Q ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime))
    exact ⟨(Nat.floor_lt hFirstInputUniform).1 hQ'.1, (Nat.le_floor_iff (by linarith)).1 hQ'.2⟩
  have hTermBitBound : ∀ Q ∈ s, IsDiscriminantCoprimePrime L Q := by
    intro Q hQ
    intro hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) (Int.ofNat_dvd_left.1 hdvd)
    have h3 : ((Q : ℕ) : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by exact_mod_cast h2
    grind
  have hPrimeProductCastEq : ∏ Q ∈ s, ((Q : ℕ) : ℝ) =
      ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := Finset.prod_subtype_eq_prod_filter _
  obtain ⟨t, scalarExtensionGaloisAction, h1, h2⟩ := FiniteSubproductSelection.exists_subset_prod_between (fun Q : Nat.Primes ↦ ((Q : ℕ) : ℝ))
    (4 * Z) X (by linarith) hX s (fun Q hQ ↦ ⟨by positivity, (hmem Q hQ).2⟩) (by
    rw [hPrimeProductCastEq]
    have hpos : ∀ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (0 : ℝ) < p := fun p hp ↦ by
      exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hP := Finset.prod_pos hpos
    rw [← Real.log_le_log_iff (by linarith) hP, Real.log_prod (fun p hp ↦ (hpos p hp).ne'),
      sum_log_primes_quad_window_eq_theta Z hFirstInputUniform]
    linarith [ha Z hSlopeAnalytic])
  refine ⟨t, fun Q hQ ↦ ⟨hTermBitBound Q (scalarExtensionGaloisAction hQ), hmem Q (scalarExtensionGaloisAction hQ)⟩, ?_, ?_⟩
  · simp_all
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DyadicRounding

/-- A monotone sequence bounded below by one admits monotone dyadic upper approximations within a factor of four. -/
theorem exists_monotone_pow_two_approx (X : ℕ → ℝ) (hX : ∀ n, 1 ≤ X n) (hmono : Monotone X) :
    ∃ e : ℕ → ℕ, Monotone e ∧ ∀ n, X n ≤ 2 ^ e n ∧ (2 : ℝ) ^ e n ≤ 4 * X n := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  choose k hk using fun n ↦ exists_nat_pow_near (hX n) htwo
  refine ⟨fun n ↦ k n + 1, ?_, fun n ↦ ⟨(hk n).2.le, ?_⟩⟩
  · intro i j hij
    exact Nat.succ_le_of_lt ((pow_lt_pow_iff_right₀ htwo).1
      ((hk i).1.trans_lt ((hmono hij).trans_lt (hk j).2)))
  · rw [pow_succ]
    linarith [(hk n).1, hX n]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DyadicRounding
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationParameterBounds

theorem neg_div_pow_le_inv_pow_of_mul_le {T : ℝ} (hSummationOrLowerBound : 1 ≤ T) {windowWidthExponent fieldDegreeNat windowLowerExponent : ℕ} (hd : 1 ≤ fieldDegreeNat) (h : windowWidthExponent * (3 * fieldDegreeNat) ≤ windowLowerExponent) :
    T ^ (-((windowLowerExponent : ℝ) / (3 * (fieldDegreeNat : ℝ)))) ≤ (T ^ windowWidthExponent)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hSummationOrLowerBound
  have hFieldDegreeCastGeOne : (1 : ℝ) ≤ fieldDegreeNat := by simp_all
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((windowWidthExponent * (3 * fieldDegreeNat) : ℕ) : ℝ) ≤ (windowLowerExponent : ℝ) := by gcongr
  simp_all

theorem target_mass_le_norm_sq_placed_add {T C Y Λ : ℝ} {a z A} (hSummationOrLowerBound : 1 ≤ T) (hGrowthOrNonneg : 0 < C) (hExponentLeT : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have hTargetNonzero : 0 < T := by linarith
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]
    exact (pow_le_pow_right₀ hSummationOrLowerBound hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ (pow_pos hTargetNonzero z)]
    linarith
  have h3 := mul_le_mul_of_nonneg_left hExponentLeT (pow_pos hTargetNonzero a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ hGrowthOrNonneg]
                                            linarith
  linarith

/-- A single product lower bound provides bounds for scaled auxiliary powers, window products, and exponentials. -/
theorem product_budget_bounds_of_large_target {T Y N} {W m : ℕ} (hSummationOrLowerBound : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  rw [mul_pow] at hN
  have hprod {V : ℝ} {k : ℕ} (hk : k ≤ 2 * m + 2) (hV0 : 0 ≤ V)
      (hV : V ≤ (T ^ W) ^ (2 * m + 2)) : (2 * Y) ^ k * V ≤ N :=
    (mul_le_mul (pow_le_pow_right₀ (by linarith) hk) hV hV0 (by positivity)).trans hN
  have hW : T ^ W ≤ (T ^ W) ^ (2 * m + 2) :=
    le_self_pow₀ (one_le_pow₀ hSummationOrLowerBound) (by omega)
  refine ⟨fun _ ↦ hprod (by omega), fun _ hV0 hV ↦ hprod (by omega) hV0 (hV.trans hW),
    fun V hV0 hV ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [pow_one] using hprod (k := 1) (by omega) hV0 (hV.trans hW)
  · have h1 : Real.exp (m : ℝ) ≤ (2 * Y) ^ (2 * m) := by
      rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by simp, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by nlinarith [Real.exp_one_lt_d9]) _
    exact (Real.exp_le_exp.mpr hx).trans (h1.trans (by
      simpa using hprod (V := 1) (k := 2 * m) (by omega) zero_le_one
        (one_le_pow₀ (one_le_pow₀ hSummationOrLowerBound))))

/-- The log of a product with a rounded dyadic factor is bounded by the prime logarithm contribution plus a scale dependent margin. -/
theorem log_dyadic_modulus_factor_le {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (hComponentIdentity : 0 < v) (statusFlagWeight : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (hTargetNonzero : 0 < T)
    (hPositiveMargin : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := by positivity
  have hLowerBudgetEstimate : (8 * m0 : ℝ) ≠ 0 := by linarith
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero hLowerBudgetEstimate (pow_pos hTargetNonzero _).ne') hrp.ne', Real.log_mul hLowerBudgetEstimate (pow_pos hTargetNonzero _).ne',
      Real.log_pow, Real.log_rpow hq]
    simp
  have log_node_abs_le_sq := (Real.log_le_log hpos (by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          bound
      _ = _ := by ring)).trans_eq hR
  have hBasePos := (Real.log_nonneg (by linarith)).trans hPositiveMargin
  nlinarith

/-- The squared prime scaled quadratic window is at least the fourth power and satisfies the stated polynomial upper bound. -/
theorem prime_scaled_fourth_pow_bounds {m q : ℝ} {B} (hm : 4 ≤ m) (hLowerEndpoint : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hqm : 0 ≤ q * m ^ 2 := by positivity
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := by nlinarith
    nlinarith
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]
      nlinarith
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    nlinarith

/-- The exponential grid endpoint and its index fit within a scale dominating the specified powers of the base parameter. -/
theorem exp_endpoint_and_index_le_scale {m T q E K} {B c c'} (hm : 200 ≤ m) (hScalarSignOrAnnihilation : 0 < q) (hq : q ≤ m ^ (2 * B))
    (hSummationOrLowerBound : m ^ (c + 2 * B + 3) ≤ T) (hTermwiseComparison : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  have scale {C z : ℝ} {k j : ℕ} (hC0 : 0 ≤ C) (hC : C ≤ m) (hz : z ≤ m ^ (2 * B))
      (hj : k + 2 * B + 1 = j) : C * m ^ k * z ≤ m ^ j := by
    calc C * m ^ k * z ≤ C * m ^ k * m ^ (2 * B) := by gcongr
      _ ≤ m * m ^ k * m ^ (2 * B) := by gcongr
      _ = m ^ j := by rw [← hj]; ring
  have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hScalarSignOrAnnihilation]
  exact ⟨hE.trans ((scale (by norm_num) (by linarith) hq (by omega)).trans hSummationOrLowerBound),
    hK.trans ((scale (by norm_num) (by linarith) (hl.trans hq) (by omega)).trans hTermwiseComparison)⟩

theorem four_mul_self_le_fourth_pow {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem mul_sq_le_cube_of_le {m ℓ : ℝ} (hBasePos : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ hBasePos hℓ 2
  nlinarith

theorem linear_log_budget_le_window {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (integerNodeProjectiveConv : m ^ 4 ≤ Z) : x ≤ Z := by
  exact hx.trans ((show (2 * m + 2) * ℓ ≤ 4 * m * m by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : 0 ≤ 2 * m + 2)
    nlinarith).trans ((four_mul_self_le_fourth_pow hm).trans integerNodeProjectiveConv))

theorem two_mul_le_scaled_div {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (hLeadingTermCondition : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  nlinarith

/-- Constructs monotone dyadic exponents and positive moduli with the prescribed factorization and logarithmic bounds. -/
theorem exists_dyadic_modulus_schedule {T q ℓ d} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (hSummationOrLowerBound : 1 ≤ T) (hLowerEndpoint : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (hPositiveMargin : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (componentModulus : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, componentModulus n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < componentModulus n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ componentModulus n) ∧ ∀ n : ℕ, (componentModulus n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have hTargetNonzero : 0 < T := by linarith
  have hScalarSignOrAnnihilation : 0 < q := by linarith
  obtain ⟨e, hDyadicExponentMonotone, he⟩ := DyadicRounding.exists_monotone_pow_two_approx (fun n ↦ T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n ↦ one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSummationOrLowerBound) (Real.one_le_rpow hLowerEndpoint (by positivity)))
    (fun i j h ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLowerEndpoint (by gcongr))
      (pow_pos hTargetNonzero a).le)
  have hv1 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos hTargetNonzero a)).ne'
  have hCeilScalePowLeTwice : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos hTargetNonzero a).le
    linarith [one_le_pow₀ (n := a) hSummationOrLowerBound]
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n ↦
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := by bound
  refine ⟨e, _, fun n ↦ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n ↦ rfl,
    fun n ↦ lt_of_lt_of_le hN₀ (hN n), fun n ↦ (he n).1, hDyadicExponentMonotone, fun n ↦ ?_,
    fun n ↦ by exact_mod_cast hN n, fun n ↦ by push_cast
                                               ring⟩
  have h := log_dyadic_modulus_factor_le (by exact_mod_cast hm₀) (by exact_mod_cast hv1) hCeilScalePowLeTwice (he n).2 hScalarSignOrAnnihilation hTargetNonzero hPositiveMargin hT
  grind

/-- A doubled window endpoint times a scale power is positive, dominates the doubled endpoint, and is bounded by a rounded power. -/
theorem twice_window_mul_pow_bounds {T Y windowGrowthExponent : ℝ} {W EncodedSlotCoordinate : ℕ} (hT : 2 ≤ T) (hLocalComponentIdentity : 1 ≤ Y) (hY : Y ≤ T ^ windowGrowthExponent)
    (hBt : windowGrowthExponent ≤ EncodedSlotCoordinate) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (EncodedSlotCoordinate + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hBaseMulPowNonneg : Y ≤ T ^ EncodedSlotCoordinate := by
    have h := Real.rpow_le_rpow_of_exponent_le hSummationOrLowerBound hBt
    rw [Real.rpow_natCast] at h
    linarith
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) (one_le_pow₀ hSummationOrLowerBound)⟩
  calc 2 * Y * T ^ W ≤ T * T ^ EncodedSlotCoordinate * T ^ W := by gcongr
    _ = T ^ (EncodedSlotCoordinate + 1 + W) := by ring

theorem two_mul_param_le_scale_of_cube_le {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  linarith

/-- The log of the auxiliary prime product times the modulus factor fits within the quadratic logarithmic budget. -/
theorem log_modulus_product_le_of_window {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (integerNodeProjectiveConv : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (hFourWindowLeLogScaleBase : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (hLogProductTargetLe : Real.log X ≤ (2 * m + 2) * ℓ) (hLogModQNonneg : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (hLogModulusFactorLe : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have hlog : Real.log N ≤ ℓ + Real.log X := by
    refine (Real.log_le_log hN hNX).trans ?_
    rw [Real.log_mul (by positivity) (by linarith : X ≠ 0)]
    linarith [(Real.log_le_log (by positivity) hFourWindowLeLogScaleBase).trans hM]
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) hLogModQNonneg) hd).trans
      (mul_le_mul_of_nonneg_left hlq (by linarith))
  nlinarith [mul_nonneg (show 0 ≤ m - 1 by linarith) (show 0 ≤ (2 * a + 7 : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hℓ (show 0 ≤ m by linarith)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationParameterBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationScaleConstruction

/-- Constructs a full scale, a matching one dimensional scale, and a geometric grid with compatibility at the prescribed enlarged scales. -/
theorem exists_paired_scales_and_grid {L} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)
    (ω : PrimeWeightDistribution) {primeWindowStart m : ℕ} {T η} {K scaleErrorExponent gridPrecisionExponent secondWeightBound W windowWidthExponent : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ scaleErrorExponent)
    (hAB : 4 * (scaleErrorExponent + 1) ≤ gridPrecisionExponent) (hCoordinateFactorsThrough : scaleErrorExponent ≤ windowWidthExponent) (hBg : 1 ≤ secondWeightBound) (hm : 1 ≤ m)
    (hPrimeSupportWindow : ω.HasPrimeSupportInClosedInterval primeWindowStart (2 * primeWindowStart)) (hPrimePowerLogBound : ((2 * m : ℕ) : ℝ) * Real.log (2 * (primeWindowStart : ℝ)) ≤ T)
    (hLogArgumentExpansion : Real.log (2 * (primeWindowStart : ℝ)) ≤ T) (hΛ : T ^ ((secondWeightBound + scaleErrorExponent) * 20) ≤ ω.Λ) (hEtaPos : 0 < η)
    (hMeshLeOneFiftieth : η ≤ 1 / 50) (hScaleProductEstimate : (K : ℝ) ≤ T) (hExpGridEndpointLeScale : Real.exp (K * η) ≤ T) (hYW : T ^ W ≤ (primeWindowStart : ℝ))
    (hWindowPowerLePrimeMass : T ^ W ≤ ω.Λ) (hShortPrimeSupport : w.HasTripleDivisorWindow ω primeWindowStart (T ^ windowWidthExponent)⁻¹) (data_const_le_T : w.fieldConstant ^ 10 ≤ T) :
    ∃ (sc sc₁ : DigitApproximationScales) (g : IsScaledIntegral), sc.ω = ω ∧ sc.n = 2 * m ∧ sc.T = T ∧ sc.e = (T ^ scaleErrorExponent)⁻¹ ∧
      sc.τ = (T ^ gridPrecisionExponent)⁻¹ ∧ sc.G = T ^ secondWeightBound ∧ sc.lo = primeWindowStart ∧ sc.Y = 2 * primeWindowStart ∧
      sc₁.ω = ω ∧ sc₁.n = 1 ∧ sc₁.T = T ∧ sc₁.e = (T ^ scaleErrorExponent)⁻¹ ∧ sc₁.τ = (T ^ gridPrecisionExponent)⁻¹ ∧ sc₁.G = T ^ secondWeightBound ∧
      sc₁.lo = primeWindowStart ∧ sc₁.Y = 2 * primeWindowStart ∧ g.β = T ^ gridPrecisionExponent ∧ g.η = η ∧ g.K = K ∧
      (∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ gridPrecisionExponent → (T ^ gridPrecisionExponent * T₀) ^ j ≤ T ^ W →
        (T ^ windowWidthExponent)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.HasScaledFieldWindow j sc g T₀) ∧
      ∀ j : ℕ, j ≤ scaleErrorExponent → (T ^ gridPrecisionExponent * T) ^ j ≤ T ^ W → w.HasAccurateFieldWindow j sc g := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hTargetNonzero : 0 < T := by linarith
  have hProfileLeT : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h ↦ pow_le_pow_right₀ hSummationOrLowerBound h
  have hTimeScalePos := fun n ↦ pow_pos hTargetNonzero n
  have hScaleLePositivePow := fun n h ↦ by have := hProfileLeT 1 n h; rwa [pow_one] at this
  have hTopPowFourLeG := hScaleLePositivePow secondWeightBound hBg
  have hTimeErrorComparison : (T ^ scaleErrorExponent)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hTargetNonzero (hScaleLePositivePow scaleErrorExponent hA1)
  have hCellWeightUpperEstimate : (T ^ gridPrecisionExponent)⁻¹ ≤ ((T ^ scaleErrorExponent)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    bound
  have hPrimeMassLeadsScaleBudget : (T ^ secondWeightBound / (T ^ scaleErrorExponent)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, hScalePrimeWeightsEq, hScaleDimensionEq, hBaseScaleEq, hInitialScaleErrorBound, hScaleGridToleranceEq, hInitialGLeExtended, hScaleWindowStartEq, hScaleWindowEndEq⟩ := exists_prime_weight_scale_data ω hPrimeSupportWindow (by omega)
    hPrimePowerLogBound (by linarith) hTopPowFourLeG (inv_pos.2 (hTimeScalePos scaleErrorExponent)) hTimeErrorComparison (inv_pos.2 (hTimeScalePos gridPrecisionExponent)) hCellWeightUpperEstimate hPrimeMassLeadsScaleBudget
  obtain ⟨sc₁, hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower, hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter⟩ := exists_prime_weight_scale_data ω hPrimeSupportWindow le_rfl
    (by simp_all) (by linarith) hTopPowFourLeG (inv_pos.2 (hTimeScalePos scaleErrorExponent)) hTimeErrorComparison
    (inv_pos.2 (hTimeScalePos gridPrecisionExponent)) hCellWeightUpperEstimate hPrimeMassLeadsScaleBudget
  obtain ⟨g, hGridBetaPos, hGridEtaPos, hGridLengthEq⟩ : ∃ g : IsScaledIntegral, g.β = T ^ gridPrecisionExponent ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ gridPrecisionExponent, η, K, hTimeScalePos gridPrecisionExponent, hEtaPos, hMeshLeOneFiftieth⟩, rfl, rfl, rfl⟩
  have hEnlargedScaleCompatible : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ gridPrecisionExponent → (T ^ gridPrecisionExponent * T₀) ^ j ≤ T ^ W →
      (T ^ windowWidthExponent)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.HasScaledFieldWindow j sc g T₀ := fun j T₀ h1 h2 h3 h4 ↦ by
    have hReplicationSlope := ShuktaAnalyticData.HasTripleDivisorWindow.mono w h4 hShortPrimeSupport
    refine ⟨?_, ?_, data_const_le_T.trans h1⟩
    · unfold HasScaledPrimeWindow
      rw [hGridLengthEq, hGridEtaPos, hGridBetaPos, hScaleWindowStartEq, hScalePrimeWeightsEq, hScaleWindowEndEq, Nat.floor_natCast]
      exact ⟨hScaleProductEstimate.trans h1, hExpGridEndpointLeScale.trans h1, h2, h3.trans hYW, h3.trans hWindowPowerLePrimeMass, rfl, hReplicationSlope.1, le_rfl⟩
    simp_all
  refine ⟨sc, sc₁, g, hScalePrimeWeightsEq, hScaleDimensionEq, hBaseScaleEq, hInitialScaleErrorBound, hScaleGridToleranceEq, hInitialGLeExtended, hScaleWindowStartEq, hScaleWindowEndEq, hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower,
    hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter, hGridBetaPos, hGridEtaPos, hGridLengthEq, hEnlargedScaleCompatible, fun j hj h3 ↦ ?_⟩
  have hwl : w.HasScaledFieldWindow j sc g sc.T := by
    bound
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [hInitialScaleErrorBound, hBaseScaleEq]; bound
  · rw [hGridBetaPos, hScaleGridToleranceEq]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationScaleConstruction
end
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.PrimeDifferenceErrorBounds

/-- Collects degree, grid, and weighted prime errors into a uniform logarithmic power bound for the prime difference estimate. -/
theorem weighted_prime_difference_error_le {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {idxType a m ℓ β T η K z lq d ce fieldConstant boxBoundA boxBoundB scaleNNReal X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (hLogBoundLeMesh : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ idxType) (ha : 0 < a) (hβ : 0 < β) (hBetaLeNormalizationScale : β ≤ a)
    (hStepIndexBound : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * idxType + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (hSubgradBound : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (hEtaMPowLeOne : η * m ≤ 1) (hK : 0 ≤ K) (hGridSpacingBound : K * η ≤ 2 * ℓ) (hNormNonneg : 0 ≤ z) (hMeanAbsBound : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (hLogModQNonneg : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (hUniformConstantNonneg : 0 ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ ℓ)
    (hLogNatBoundNonneg : 0 ≤ scaleNNReal) (hIndexSideOfCutoff : scaleNNReal ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : boxBoundA ≤ ∑ α, r α * a * (scaleNNReal + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (hAggregateUpperBound : boxBoundB ≤ k * a * ℓ ^ c)
    (hNormOrOrbitWitness : (∑ α, r α) * idxType * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      boxBoundA + boxBoundB - (1 - η) * scaleNNReal * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * fieldConstant ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * fieldConstant ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * scaleNNReal + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := open Finset Real in by
  have hm : 0 < m := by linarith
  have ht := hm.trans_le hStepIndexBound
  have hl := one_le_two.trans hℓ
  rw [pow_add, pow_mul']
  set u := ℓ ^ c
  have hu : 1 ≤ u := one_le_pow₀ hl
  have hu0 := zero_lt_one.trans_le hu
  set W := ∑ i, r i
  set N := ∑ i, r i * n i
  set H := ∑ i, hi i
  let q (Q : Nat.Primes) : ℝ := Q.val
  let w Q := sh Q * log (q Q)
  set S := ∑ Q ∈ Ps, w Q * f Q
  have isum {g : Fin k → ℝ} {b} (h : ∀ i, g i ≤ b) : ∑ i, g i ≤ k * b := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ g b fun i _ ↦ h i
  have up := isum fun i ↦ (hr i).2
  have lo : (k : ℝ) ≤ W * 2 := by
    have h := isum fun i ↦ neg_le_neg (hr i).1
    rw [sum_neg_distrib] at h
    linarith
  have hW := pos_of_mul_pos_left ((Nat.cast_pos.2 hk).trans_le lo) zero_le_two
  have hH : 0 ≤ H := sum_nonneg fun i _ ↦ (hhi i).1
  have hx := (div_pos hm hu0).trans_le hκ
  set F := W * idxType * a
  have hF : 0 < F := by positivity
  set Z := (10 : ℝ) ^ 4 * fieldConstant ^ 2 * (m ^ 2)⁻¹
  have hZ : Z * sqrt z * m ≤ 10 ^ 4 * ℓ ^ 4 := by
    dsimp [Z]
    field_simp
    calc
      _ ≤ ℓ ^ 2 * (m * ℓ ^ 2) := by
        gcongr
        apply (sqrt_le_left (by positivity)).2
        have h : 1 ≤ m * ℓ := by bound
        linear_combination hMeanAbsBound + m * ℓ ^ 3 * h
      _ = _ := by ring
  let C0 : ℝ := c * (8 + 2 * ce * ℓ) + 16 * ℓ + 20000 * ℓ ^ 4 + 6
  let C := C0 + 2 * u + 100
  have hq Q : 1 ≤ q Q := Nat.one_le_cast.2 Q.2.one_lt.le
  let e i Q := 4 * n i * E i / q Q +
    β / T * log (r i * a / β) + 4 * η * s i Q * (K * η)
  let b i Q := 3 * β / T +
    Z * (2 * m * a / q Q) * sqrt z +
    3 * η * s i Q + ce * (2 * m) * ℓ * hi i / q Q
  have step i Q :
      e i Q + b i Q ≤ a * C0 / q Q + 5 * a / T := by
    have hQ := zero_lt_one.trans_le (hq Q)
    have := (hE i).1
    have := (hs i Q).1
    dsimp [e, b, C0]
    linear_combination (norm := (dsimp [q]
                                 field_simp
                                 grind))
      4 / q Q * (E i * (hn i).2 + 2 * m * (hE i).2) +
      (β * log_le_self (div_nonneg (mul_nonneg (one_half_pos.le.trans (hr i).1) ha.le) hβ.le) +
        a * (hr i).2 + 3 * hBetaLeNormalizationScale) / T +
      4 * η * s i Q * hGridSpacingBound + (8 * ℓ + 3) *
        (η * (hs i Q).2 + 2 * a / q Q * hEtaMPowLeOne) +
      2 * a / q Q * hZ + 2 * ce * m * ℓ / q Q * (hhi i).2
  have hAB : (∑ Q ∈ Ps, w Q * ((∑ i, e i Q) + (k : ℝ) * (2 * u + 100) * a / q Q)) +
      (∑ Q ∈ Ps, w Q * ∑ i, b i Q) ≤ k * a * (C * (2 * ℓ + 2) + 10) := calc
    _ ≤ ∑ Q ∈ Ps, (k * a * C * (w Q / q Q) + 5 * k * a / T * w Q) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun Q _ ↦ ?_
      rw [← mul_add, add_right_comm, ← sum_add_distrib]
      have := mul_nonneg (hSubgradBound Q).1 (log_nonneg (hq Q))
      linear_combination w Q * (isum fun i ↦ step i Q)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linear_combination (norm := (field_simp
                                   linarith)) k * a * C * hS1 + 5 * k * a / T * hS0
  let v := lq / d
  have hd0 := zero_lt_one.trans_le hd
  have hv := div_nonneg hLogModQNonneg hd0.le
  have hv' := (div_le_self hLogModQNonneg hd).trans hlq
  have hDA' : boxBoundA ≤ a * W * (scaleNNReal + v + (2 * ce + 3) * ℓ) + a * v * N + k * a * u := by
    refine hDA.trans_eq ?_
    simp only [W, N, v, mul_sum, sum_mul, mul_add, ← sum_add_distrib]
    congr 2
    grind
  rw [sum_sub_distrib, ← sum_mul] at hNormOrOrbitWitness
  have hHm : H * m ≤ k * c * a := by
    apply (le_div_iff₀ hm).1
    simpa only [mul_div_assoc, ← mul_assoc] using isum fun i ↦ (hhi i).2
  let P : ℝ := 2 * C * (ℓ + 1) + 22 + 20000 * ℓ ^ 6 +
    (2 + c) * ℓ ^ 2 + 2 * ℓ * (u + 2 * ce + 5) + 2 * u
  have hf : F * S ≤ 4 * F * v + k * a * P := by
    dsimp [P]
    linear_combination hNormOrOrbitWitness + hDA' + hAggregateUpperBound + hAB +
      mul_nonneg (mul_nonneg hη hLogNatBoundNonneg) hH +
      (a * W * η + H + 2 * k * a * Z * sqrt z) * hIndexSideOfCutoff +
      ℓ ^ 2 * (a * W * hEtaMPowLeOne + hHm + 2 * k * a * hZ) +
      a * v * hnr + a * (ℓ ^ 2 + v + (2 * ce + 3) * ℓ) * up +
      k * a * (u + 2) * hv' + 10 * k * hBetaLeNormalizationScale
  set D := ((c : ℝ) + ce + 1) ^ 2
  have hP : P + 100 * c * ℓ ≤ 5000000 * D * u * ℓ ^ 6 := by
    obtain ⟨L, hL, hl'⟩ := exists_nonneg_add_of_le hl
    obtain ⟨U, hU, hu'⟩ := exists_nonneg_add_of_le hu
    apply sub_nonneg.mp
    simp only [P, C, C0, D, ← hu', ← hl']
    ring_nf
    positivity
  apply le_of_mul_le_mul_left _ hF
  linear_combination (norm := (dsimp [v]
                               field_simp
                               linarith)) F * (hX + hY) + hf +
    P / m * (k * a * (div_le_iff₀ hu0).1 hκ + idxType * u * a * lo) +
    F / m * (2 * u * hP + 200 * c * ℓ * hu + 10000000 * D * u ^ 2 * pow_le_pow_right₀ hl (by decide : 6 ≤ 8))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.PrimeDifferenceErrorBounds
end
end
