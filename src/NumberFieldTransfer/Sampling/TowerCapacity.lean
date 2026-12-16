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

theorem modular_basis_repr_sub (q : ℕ) (x y : 𝓞 L) : reduceBasisCoords b q (x - y) = reduceBasisCoords b q x - reduceBasisCoords b q y := by
  simpa [reduce_basis_coords_hom_apply b] using (reduceBasisCoordsHom b q).map_sub x y

theorem modular_repr_eq_iff_sub_eq_mul (q : ℕ) (x y : 𝓞 L) :
    reduceBasisCoords b q x = reduceBasisCoords b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← reduce_basis_coords_eq_zero_iff b, modular_basis_repr_sub, sub_eq_zero]

/-- The difference between an unreduced translated lift and its reduced lift belongs to the principal modulus ideal. -/
theorem lift_add_sub_lift_sum_mem_span (q : ℕ) [NeZero q] (r : modularBasisCoordinates D q) (ρ : 𝓞 L) :
    liftModularBasisVector b r + ρ - liftModularBasisVector b (r + reduceBasisCoords b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← reduce_basis_coords_eq_zero_iff b, modular_basis_repr_sub, reduce_basis_coords_add b, reduce_basis_coords_lift b, reduce_basis_coords_lift b, sub_self]

def geometricProfileSum (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : modularBasisCoordinates D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (lift_add_sub_lift_sum_mem_span (b := b) q r ρ)).choose

theorem carry_mul_modulus_eq_lift_diff (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : modularBasisCoordinates D q) :
    geometricProfileSum b q ρ r * (q : 𝓞 L) = liftModularBasisVector b r + ρ - liftModularBasisVector b (r + reduceBasisCoords b q ρ) :=
  (Ideal.mem_span_singleton'.1 (lift_add_sub_lift_sum_mem_span (b := b) q r ρ)).choose_spec

/-- The equivalence translating the terminal R and Z coordinates with a correction for the carry in the R coordinate. -/
def translationShear (ρ ζ : 𝓞 L) : modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀ ≃ modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (reduceBasisCoords b G.rModulus ρ))
    fun r => Equiv.addRight (reduceBasisCoords b G.B₀ (ζ + (G.R' : 𝓞 L) * G.weightedSuffixSum * geometricProfileSum b G.rModulus ρ r))

/-- The terminal coordinate shear translates the top residue by the corresponding linear combination of the tower ideal generators. -/
theorem top_shear_eq_add_translation (ρ ζ l : 𝓞 L) (p : modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀) :
    reduceBasisCoords b (G.M 0) (l + G.weightedSuffixSum * liftModularBasisVector b (translationShear G ρ ζ p).1 + (G.S : 𝓞 L) * liftModularBasisVector b (translationShear G ρ ζ p).2) =
      reduceBasisCoords b (G.M 0) (l + G.weightedSuffixSum * liftModularBasisVector b p.1 + (G.S : 𝓞 L) * liftModularBasisVector b p.2) +
        reduceBasisCoords b (G.M 0) (ρ * G.weightedSuffixSum + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [translationShear, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := geometricProfileSum b G.rModulus ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.weightedSuffixSum * κ
  have h1 := carry_mul_modulus_eq_lift_diff (b := b) G.rModulus ρ r
  have h2 : liftModularBasisVector b (z + reduceBasisCoords b G.B₀ w) - (liftModularBasisVector b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← modular_repr_eq_iff_sub_eq_mul (b := b), reduce_basis_coords_lift b, reduce_basis_coords_add b _ (liftModularBasisVector b z) w, reduce_basis_coords_lift b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.rModulus : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [PrimePowerResidueTower.rModulus, PrimePowerResidueTower.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [PrimePowerResidueTower.M, PrimePowerResidueTower.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← reduce_basis_coords_add b, modular_repr_eq_iff_sub_eq_mul (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.weightedSuffixSum * h1

end TowerTranslationShear

open TowerTranslationShear in
/-- The joint distribution of the replicated top residues is invariant under coordinatewise translations from the tower ideal. -/
theorem prob_top_mem_invariant_ideal_shift {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → modularBasisCoordinates D (G.M 0))) :
    uniformEventProb (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      uniformEventProb (fun ω => (fun j : Fin G.N => top G j ω + reduceBasisCoords b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ hTranslationDecomposition using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.rCopies j ω, G.zCopies j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k))).prodCongr
    ((Equiv.refl (modularBasisCoordinates D G.B₀)).prodCongr ((Equiv.refl (modularBasisCoordinates D G.rModulus)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => translationShear G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.B₀ × modularBasisCoordinates D G.rModulus ×
      (Fin G.N → modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀) → Fin G.N → modularBasisCoordinates D (G.M 0) := fun y j =>
    reduceBasisCoords b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * liftModularBasisVector b (y.1 k)) +
      G.weightedSuffixSum * liftModularBasisVector b (y.2.2.2 j).1 + (G.S : 𝓞 L) * liftModularBasisVector b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have hShearAddsTranslation : ∀ y, F (Φ y) = fun j => F y j + reduceBasisCoords b (G.M 0) (t j) := by
    intro y; funext j
    rw [← hTranslationDecomposition j]
    exact top_shear_eq_add_translation G _ _ _ _
  have hU : IsLocallyUniform Y := G.unitIntervalMeasure
  have hU' : IsLocallyUniform fun ω => Φ (Y ω) := DigitProbabilityLemmas.locally_uniform_comp_equiv hU Φ
  have e1 := DigitProbability.eventProb_uniform_eq_indicator_average hU (fun y => F y ∈ S')
  have e2 := DigitProbability.eventProb_uniform_eq_indicator_average hU' (fun y => F y ∈ S')
  have l1 : uniformEventProb (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = uniformEventProb (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have scaled_q_le_row_capacity : uniformEventProb (fun ω => (fun j : Fin G.N => top G j ω + reduceBasisCoords b (G.M 0) (t j)) ∈ S') =
      uniformEventProb (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [hShearAddsTranslation]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans scaled_q_le_row_capacity.symm))

end ShuktaAnalysis.Field.TowerResidueCopies
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

theorem joint_uniform_split_top_digit {j : ℕ} (hj : j < G.N) : IsLocallyUniform (top G j) := by
  classical
  let querySlot : Fin G.N := ⟨j, hj⟩
  have h1 := (locally_uniform_pair_iff (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.rCopies i ω, G.zCopies i ω)))).mp G.unitIntervalMeasure
  have h2 := (locally_uniform_pair_iff (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.rCopies i ω, G.zCopies i ω)))).mp h1.2.1
  have h3 := (locally_uniform_pair_iff (E := G.R) (E' := fun ω (i : Fin G.N) => (G.rCopies i ω, G.zCopies i ω))).mp h2.2.1
  have hW : IsLocallyUniform fun ω => (G.rCopies j ω, G.zCopies j ω) :=
    ((locally_uniform_pi_iff (E := fun (i : Fin G.N) ω => (G.rCopies i ω, G.zCopies i ω))).mp h3.2.1).1 querySlot
  have hInputSideIndep : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.rCopies j ω, G.zCopies j ω)) :=
    h1.2.2.mono (DigitProbabilityLemmas.determined_by_refl _) (fun ω ω' h => congrArg (fun p => p.2.2 querySlot) h)
  have hP : IsLocallyUniform fun ω => ((fun k : Fin G.n => G.X k ω), (G.rCopies j ω, G.zCopies j ω)) :=
    locally_uniform_pair_iff.mpr ⟨h1.1, hW, hInputSideIndep⟩
  have hQ : IsLocallyUniform fun ω => (((fun k : Fin G.n => G.X k ω), G.zCopies j ω), G.rCopies j ω) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨hInputAndChosenCopiesUniform, -, hFamilyCompatibility⟩ := locally_uniform_pair_iff.mp hQ
  have hXZ : IsLocallyUniform fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    locally_uniform_pair_iff.mpr ⟨h1.1, h2.1, h1.2.2.mono (DigitProbabilityLemmas.determined_by_refl _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 hInputAndChosenCopiesUniform.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hXZ hInputAndChosenCopiesUniform)
  have hActionShiftsX : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have hRenamedVariableEq : ∀ ω, G.Z (g.1.symm ω) = G.zCopies j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have hConstructionWitness : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [hActionShiftsX ω k (Finset.mem_range.mp hk)]
  have hB := G.uniform_large_coords (Nat.zero_le _)
  have hB' : (fun ω => reduceBasisCoords b (G.M 0) (G.has_nontrivial_field_element 0 ω)) =
      fun ω => reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ω)) :=
    funext fun ω => by rw [large_zero_eq_lift_lam_add_top G ω, reduce_basis_coords_lift]
  rw [hB'] at hB
  have hT : IsLocallyUniform fun ω => reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω)) := by
    have h := hB.renameDigits g
    have he : renameDigits g (fun ω => reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ω))) =
        fun ω => reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω)) := by
      funext ω
      show reduceBasisCoords b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z (g.1.symm ω))) = _
      rw [hConstructionWitness, hRenamedVariableEq]
    rwa [he] at h
  have hCoordinateCompatibility : Indep (fun ω => reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω))) (G.rCopies j) :=
    hFamilyCompatibility.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.zCopies j ω = G.zCopies j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show reduceBasisCoords b _ (lam G ω + _ * liftModularBasisVector b (G.zCopies j ω)) = reduceBasisCoords b _ (lam G ω' + _ * liftModularBasisVector b (G.zCopies j ω'))
      rw [hl, hz]) (DigitProbabilityLemmas.determined_by_refl _)
  have hS := (Indep.shearTransform hT hCoordinateCompatibility fun r => Equiv.addRight (reduceBasisCoords b (G.M 0) (G.weightedSuffixSum * liftModularBasisVector b r))).1
  have htop : top G j = fun ω => Equiv.addRight (reduceBasisCoords b (G.M 0) (G.weightedSuffixSum * liftModularBasisVector b (G.rCopies j ω)))
      (reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, reduce_basis_coords_add]
    abel
  rw [htop]
  exact hS

end ShuktaAnalysis.Field.TowerResidueCopies
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

/-- Translation invariance and an average equivariance error bound control the discrepancy from a uniform first coordinate independent of the second. -/
theorem prob_diff_le_of_approx_translations {A Γ Δ T : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Δ] [Fintype Δ] [Fintype T]
    [Nonempty T] (Z : DigitSampleSpace → A × Γ) (integerNodeProjectiveConv : Loc Z) (t : T → A)
    (hinv : ∀ (i : T) (S : Set (A × Γ)), uniformEventProb (fun ω => Z ω ∈ S) = uniformEventProb (fun ω => ((Z ω).1 + t i, (Z ω).2) ∈ S))
    (κ : A → Δ) (φ : T ≃ Δ) {τ : ℝ}
    (hτ : (∑ i, uniformEventProb (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T ≤ τ) (S : Set (Δ × Γ)) :
    |uniformEventProb (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
             (∑ c : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S)) / Fintype.card Δ| ≤ τ := by
  classical
  have hloc : ∀ {Θ : Type} (f : A × Γ → Θ), Loc fun ω => f (Z ω) := fun f =>
    DigitProbability.loc_map_pair integerNodeProjectiveConv (DigitProbability.local_const_variable ()) (fun z (_ : Unit) => f z)
  have e1 : ∀ c : Δ, uniformEventProb (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ w : Δ, uniformEventProb (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    DigitProbability.eventProb_eq_sum_of_finite_values (hloc fun z => (κ z.1 + c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have e2 : ∀ c : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S) =
      ∑ w : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    DigitProbability.eventProb_eq_sum_of_finite_values (hloc fun z => (c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have hsum : ∑ c : Δ, uniformEventProb (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ c : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S) := by
    calc ∑ c : Δ, uniformEventProb (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S)
        = ∑ c : Δ, ∑ w : Δ, uniformEventProb (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [e1 c]
          refine Finset.sum_congr rfl fun w _ => DigitProbability.fin_prob_congr fun ω => ?_
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2.symm ▸ h1, h2⟩
      _ = ∑ w : Δ, ∑ c : Δ, uniformEventProb (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ w : Δ, ∑ c : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          exact Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => rfl)
      _ = ∑ c : Δ, ∑ w : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ c : Δ, uniformEventProb (fun ω => (c, (Z ω).2) ∈ S) :=
          Finset.sum_congr rfl fun c _ => (e2 c).symm
  have hRealPartFormula : ∑ i : T, uniformEventProb (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S) =
      ∑ c : Δ, uniformEventProb (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) :=
    Fintype.sum_equiv φ _ _ (fun i => rfl)
  have hcard : (Fintype.card T : ℝ) = Fintype.card Δ := by exact_mod_cast Fintype.card_congr φ
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i : T, uniformEventProb (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) =
      uniformEventProb (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) := fun i =>
    hinv i {z | (κ z.1, z.2) ∈ S}
  have hq : ∀ i : T, |uniformEventProb (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
      uniformEventProb (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)| ≤
      uniformEventProb (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i) := fun i =>
    (DigitProbability.abs_eventProb_sub_le_disagreement (fun ω => (κ ((Z ω).1 + t i), (Z ω).2))
      (fun ω => (κ (Z ω).1 + φ i, (Z ω).2)) (· ∈ S)).trans
      (DigitProbability.uniform_event_prob_mono fun ω h h' => h (Prod.ext h' rfl))
  have hconst : ∑ i : T, uniformEventProb (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) =
      (Fintype.card T : ℝ) * uniformEventProb (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) := by
    rw [← Finset.sum_congr rfl fun i _ => hp i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, ← hRealPartFormula, ← hcard]
  calc |uniformEventProb (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
        (∑ i : T, uniformEventProb (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)) / Fintype.card T|
      = |(∑ i : T, (uniformEventProb (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          uniformEventProb (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))) / Fintype.card T| := by
        rw [Finset.sum_sub_distrib, hconst]
        congr 1
        field_simp
    _ = |∑ i : T, (uniformEventProb (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          uniformEventProb (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))| / Fintype.card T := by
        rw [abs_div, abs_of_pos hpos]
    _ ≤ (∑ i : T, |uniformEventProb (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          uniformEventProb (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)|) / Fintype.card T := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ i : T, uniformEventProb (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T := by
        gcongr with i
        exact hq i
    _ ≤ τ := hτ

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

namespace TowerResidueCopies

theorem uniformEventProb_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, uniformEventProb (A k) := by
  unfold uniformEventProb
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem loc_postcompose {Γ Δ : Type} {V : DigitSampleSpace → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end TowerResidueCopies

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

theorem exists_fresh_disjoint_copy_sequence {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → DigitRenamingGroup) (Y : ℕ → DigitSampleSpace → modularBasisCoordinates D N₀),
      (∀ j < G.N, (∀ k < G.n, renameDigits (g j) (G.X k) = fun ω => translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ∧
        renameDigits (g j) G.Z = G.zCopies j) ∧
      IsLocallyUniform (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, uniformEventProb (fun ω => renameDigits (g j) (fun ω => reduceBasisCoords b N₀ (G.has_nontrivial_field_element 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : DigitRenamingGroup, j < G.N →
      (∀ k < G.n, renameDigits g (G.X k) = fun ω => translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ∧
        renameDigits g G.Z = G.zCopies j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := TowerResidueCopies.exists_reindexing_extension G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := TowerResidueCopies.exists_bounded_tower_ideal_reps G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have hLogErrorTermLe : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with hFirstTermDef
  have hRepSizeLeFloor : ∀ r, basisCoeffMaxAbs b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : DigitSampleSpace → (Fin G.N → modularBasisCoordinates D (G.M 0)) := fun ω j => TowerResidueCopies.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (TowerResidueCopies.joint_uniform_split_top_digit G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → modularBasisCoordinates D (G.M 0)) → (Fin G.N → modularBasisCoordinates D N₀) := fun a j => reduceBasisCoords b N₀ (liftModularBasisVector b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with hJointWrapBoundDef
  set t : (Fin G.N → modularBasisCoordinates D N₀) → (Fin G.N → modularBasisCoordinates D (G.M 0)) := fun i j => reduceBasisCoords b (G.M 0) (rep (i j)) with hScaleFormula
  have hCoordinateErrorBound : ∀ (j : Fin G.N) (x : 𝓞 L), basisCoeffMaxAbs b x ≤ B →
      uniformEventProb (fun ω => liftModularBasisVector b (translateModularCoords b (TowerResidueCopies.top G j ω) x) ≠ liftModularBasisVector b (TowerResidueCopies.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := TowerResidueCopies.joint_uniform_split_top_digit G j.2
    have hi : Indep (TowerResidueCopies.top G j) (fun _ : DigitSampleSpace => x) :=
      (DigitProbability.indep_const_of_local hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact prob_lift_translate_ne_add_le b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → modularBasisCoordinates D N₀) (S : Set ((Fin G.N → modularBasisCoordinates D (G.M 0)) × Unit)),
      uniformEventProb (fun ω => (T ω, ()) ∈ S) = uniformEventProb (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => TowerResidueCopies.prob_top_mem_invariant_ideal_shift G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have hFiberBadCountLe : ∀ i : Fin G.N → modularBasisCoordinates D N₀,
      uniformEventProb (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : uniformEventProb (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        uniformEventProb (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          liftModularBasisVector b (translateModularCoords b (TowerResidueCopies.top G j ω) (rep (i j))) ≠ liftModularBasisVector b (TowerResidueCopies.top G j ω) + rep (i j)) := by
      refine DigitProbability.uniform_event_prob_mono fun ω hSideCondition => ?_
      by_contra hno
      push_neg at hno
      apply hSideCondition
      funext j
      show reduceBasisCoords b N₀ (liftModularBasisVector b (translateModularCoords b (TowerResidueCopies.top G j ω) (rep (i j)))) =
        reduceBasisCoords b N₀ (liftModularBasisVector b (TowerResidueCopies.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), reduce_basis_coords_add, (hrep _).2.1]
    refine h1.trans ((TowerResidueCopies.uniformEventProb_exists_le_sum _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), uniformEventProb (fun ω =>
          liftModularBasisVector b (translateModularCoords b (TowerResidueCopies.top G j ω) (rep (i j))) ≠ liftModularBasisVector b (TowerResidueCopies.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => hCoordinateErrorBound j _ (hRepSizeLeFloor _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, uniformEventProb (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → modularBasisCoordinates D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → modularBasisCoordinates D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, uniformEventProb (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → modularBasisCoordinates D N₀, τ := Finset.sum_le_sum fun i _ => hFiberBadCountLe i
      _ = τ * Fintype.card (Fin G.N → modularBasisCoordinates D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hMappedStepMeasurable := prob_diff_le_of_approx_translations (fun ω => (T ω, ())) (TowerResidueCopies.loc_postcompose hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, hJointInputFactorization⟩ := DigitProbability.exists_fresh_conditional_sampler (Z := fun _ : DigitSampleSpace => ()) (V := fun ω => κ (T ω))
    (DigitProbability.local_const_variable ()) (TowerResidueCopies.loc_postcompose hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (hMappedStepMeasurable {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : uniformEventProb (fun ω => ((), κ (T ω)) ∈ S) =
          uniformEventProb (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → modularBasisCoordinates D N₀, uniformEventProb (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → modularBasisCoordinates D N₀, uniformEventProb (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : uniformEventProb (fun ω => renameDigits (g j) (fun ω => reduceBasisCoords b N₀ (G.has_nontrivial_field_element 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        uniformEventProb (fun ω => ∃ k ∈ Finset.range G.n, liftModularBasisVector b (translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ≠
          liftModularBasisVector b (G.X k ω) + G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) + uniformEventProb (fun ω => E ω ≠ κ (T ω)) := by
      refine DigitProbability.eventProb_le_add_of_covered fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * liftModularBasisVector b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * liftModularBasisVector b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have integerNodeProjectiveConv : G.Z ((g j).1.symm ω) = G.zCopies j ω := congrFun (hg j hj).2 ω
      have hsum : TowerResidueCopies.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ((g j).1.symm ω)) =
          TowerResidueCopies.lam G ω + G.weightedSuffixSum * liftModularBasisVector b (G.rCopies j ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω) := by
        unfold TowerResidueCopies.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, integerNodeProjectiveConv]
        unfold PrimePowerResidueTower.weightedSuffixSum
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show reduceBasisCoords b N₀ (G.has_nontrivial_field_element 0 ((g j).1.symm ω)) = reduceBasisCoords b N₀ (liftModularBasisVector b (TowerResidueCopies.top G j ω))
      rw [TowerResidueCopies.large_zero_eq_lift_lam_add_top G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (TowerResidueCopies.uniformEventProb_exists_le_sum _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, uniformEventProb (fun ω => liftModularBasisVector b (translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ≠
            liftModularBasisVector b (G.X k ω) + G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => TowerResidueCopies.prob_suffix_shift_wrap_le G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine hJointInputFactorization.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le hLogErrorTermLe
      have hChosenWitnessMem : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [hJointWrapBoundDef]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end PrimePowerResidueTower
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace ShuktaAnalysis.Field.PrimePowerResidueTower.SingleCopyProjection
open Shukta Shukta.DigitFiltrations

theorem joint_uniform_swap {Γ₁ Γ₂ targetXCoord targetYp : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype targetXCoord] [Fintype targetYp]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup targetXCoord] [AddCommGroup targetYp] {N : ℕ}
    (A : DigitSampleSpace → Γ₁) (B : DigitSampleSpace → Γ₂) (C : DigitSampleSpace → targetXCoord) (rCopies : ℕ → DigitSampleSpace → targetXCoord) (zCopies : ℕ → DigitSampleSpace → targetYp)
    (h : IsLocallyUniform fun ω => (A ω, B ω, C ω, fun i : Fin N => (rCopies i ω, zCopies i ω))) (j : ℕ) (hj : j < N) :
    IsLocallyUniform fun ω => (A ω, B ω, rCopies j ω, fun i : Fin 0 => (rCopies i ω, zCopies i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × targetXCoord × (Fin N → targetXCoord × targetYp) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × targetXCoord × (Fin 0 → targetXCoord × targetYp)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (equal_fiber_sizes_of_surjective_add_hom f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end ShuktaAnalysis.Field.PrimePowerResidueTower.SingleCopyProjection

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

/-- The tower inputs, terminal Z and one selected R copy are jointly uniform with the empty replication family. -/
theorem uniform_inputs_Z_selected_R_copy (j : ℕ) (hj : j < G.N) :
    IsLocallyUniform fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.rCopies j ω, fun i : Fin 0 => (G.rCopies i ω, G.zCopies i ω)) :=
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

theorem uniform_input_marginal {k : ℕ} (hk : k < G.n) : IsLocallyUniform (G.X k) :=
  ResidueRecursion.uniform_tower_input G hk

end ShuktaAnalysis.Field.PrimePowerResidueTower

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsAdmissiblePartitionPair.selectRCopy {w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L} {G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant} {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral}
    {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.selectRCopy j hj).IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.scale_capacity_bound, h.place_prime_eq_tower_prime, h.twisted_pi_reduces_to_zero, h.base_prime_le_T, h.tower_height_le_depth_succ, h.card_le, h.tower_factor_lower_bound, h.tower_carry_error_le_tau, h.prime_power_error_le_tau_eighth, h.r_modulus_lower_bound, h.size_le, h.lift_error_pos,
    h.share, h.total_lift_error_le_scale, h.one_le_lift_capacity, h.log_lift_ratio_le_T, h.lift_capacity_le_scale, h.two_stage_error_le_scale, h.two_stage_capacity_le_scale⟩

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace ShuktaAnalysis.Field.FanoErrorBounds

theorem binEntropy_le_three_mul_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := ShuktaAnalysis.mul_log_inv_le_two_sqrt h0
  have hb := ShuktaAnalysis.one_sub_mul_log_inv_le_self (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

/-- A fourth power probability bound and a quadratic entropy contribution bound control the Fano error by twice the target parameter. -/
theorem fano_bound_le_two_mul_of_pow_four {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (hTopTimeX : x * T ≤ u ^ 2) : ShuktaAnalysis.fanoBound x T ≤ 2 * u := by
  unfold ShuktaAnalysis.fanoBound
  have hb := binEntropy_le_three_mul_sqrt h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end ShuktaAnalysis.Field.FanoErrorBounds

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Tower admissibility persists when the required capacity exponent is decreased. -/
theorem IsAdmissiblePartitionPair.antitone_in_capacity_exponent {w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L} {G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant} {c c' : ℕ} (hcc : c ≤ c') {sc : DigitApproximationScales}
    {g : IsScaledIntegral} {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.IsAdmissiblePartitionPair w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hPowerOrMembershipBound : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hSummationOrLowerBound hcc
  have hOneLeScale : 1 ≤ g.β := le_trans (one_le_pow₀ hSummationOrLowerBound) h.scale_capacity_bound.1.2.2.2.1
  have hBetaMulScaleGeOne : 1 ≤ g.β * sc.T := by nlinarith
  have hScalePowMonoLe : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hBetaMulScaleGeOne hcc
  exact { h with
    scale_capacity_bound := ⟨ShuktaAnalysis.HasAccurateScaledWindow.mono hcc h.scale_capacity_bound.1, ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData.HasScaledFieldWindow.prime_window_of_exponent_le w h.scale_capacity_bound.2 hSummationOrLowerBound hcc⟩
    tower_factor_lower_bound := le_trans hPowerOrMembershipBound h.tower_factor_lower_bound
    r_modulus_lower_bound := le_trans (mul_le_mul_of_nonneg_left hScalePowMonoLe (pow_nonneg sc.parameter_nonneg _)) h.r_modulus_lower_bound }

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
end
end

section
@[expose] public section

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
        10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)) :
    α ≤ 1 / (2 * T) := by
  have hTargetNonzero : 0 < T := by linarith
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hScalarNeZero : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have hStrictNondegeneracy : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hm0 : 0 ≤ m := le_trans hCardNatPos hnm
  have hScaleComparisonBound : √T ≤ T / 10 := by
    have hAuxiliaryNumericBound : (10 : ℝ) ≤ √T := by
      rw [show (10 : ℝ) = √((10 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h := Real.mul_self_sqrt hTargetNonzero.le
    nlinarith
  have hSqrtOrPowerScaleRelation : √T' = T ^ 10 := by
    rw [hT', show T ^ 20 = (T ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsN : √(N * T) ≤ N * (T ^ 3)⁻¹ := by
    have hTPowSevenLeN : T ^ 7 ≤ N := le_trans (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)) hN1
    have h1 : N * T ≤ (N * (T ^ 3)⁻¹) ^ 2 := by
      rw [show (N * (T ^ 3)⁻¹) ^ 2 = N ^ 2 / T ^ 6 by field_simp; try ring, le_div_iff₀ (by positivity)]
      calc N * T * T ^ 6 = N * T ^ 7 := by ring
        _ ≤ N * N := mul_le_mul_of_nonneg_left hTPowSevenLeN hScalarNeZero.le
        _ = N ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hTotalBudgetLeLS : X ≤ T ^ 2 / 120 := by
    calc X ≤ m * (2 * √T) := hX
      _ ≤ m * (T / 5) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ (T / 24) * (T / 5) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 2 / 120 := by ring
  have hCoarseFactorUpper : D ≤ β * (T ^ 2 / 120) := le_trans hD (mul_le_mul_of_nonneg_left hTotalBudgetLeLS hStrictNondegeneracy.le)
  have hAD : (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 / 120) * N * (β / T) := by
    calc (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 * N * (T ^ 3)⁻¹) * (β * (T ^ 2 / 120)) :=
          mul_le_mul (by linarith) hCoarseFactorUpper hD0 (by positivity)
      _ = (11 / 120) * N * (β / T) := by field_simp; try ring
  have hLogArgumentLeTPow17 : 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 ≤ T ^ 17 := by
    have hTermwiseComparison : (400 : ℝ) ≤ T ^ 2 := by nlinarith
    calc 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 = 100 * N * (T + 1) * T ^ 6 := by field_simp; try ring
      _ ≤ 100 * (2 * T ^ 8) * (2 * T) * T ^ 6 := by gcongr <;> linarith
      _ = 400 * T ^ 15 := by ring
      _ ≤ T ^ 2 * T ^ 15 := by gcongr
      _ = T ^ 17 := by ring
  have hLogScaleLeTime : Real.log T ≤ 2 * √T := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hTargetNonzero)
    rw [Real.log_sqrt hTargetNonzero.le] at h
    linarith
  have log_node_abs_le_sq : Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤ (17 / 5) * T := by
    have hpos : 0 < 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 := by positivity
    calc Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤ Real.log (T ^ 17) := Real.log_le_log hpos hLogArgumentLeTPow17
      _ = 17 * Real.log T := by rw [Real.log_pow]; norm_num
      _ ≤ (17 / 5) * T := by linarith
  have hLogArgumentGeOne : 0 ≤ Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((T ^ 3)⁻¹) ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hSummationOrLowerBound)
    have hOneLeParamN : 1 ≤ N := le_trans (one_le_pow₀ hSummationOrLowerBound) hN1
    have h2 : (1 : ℝ) ≤ 100 * N * (T + 1) := by nlinarith
    linarith
  have hE : 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤
      (1 / 6) * N * (β / T) := by
    rw [show 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ = 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 by field_simp]
    have hPolynomialOverheadBound : (100000000 : ℝ) ≤ T ^ 4 := by
      calc (100000000 : ℝ) = 100 ^ 4 := by norm_num
        _ ≤ T ^ 4 := by gcongr
    have hβ' : 816 * 10 ^ 5 * T ^ 16 ≤ β := by
      calc 816 * 10 ^ 5 * T ^ 16 ≤ T ^ 4 * T ^ 16 := by gcongr; linarith
        _ = T ^ 20 := by ring
        _ ≤ β := hβ
    have hNormOrOrbitWitness : (136 * 10 ^ 5) * T ^ 15 ≤ (1 / 6) * (β / T) := by
      rw [show (1 / 6) * (β / T) = β / (6 * T) by field_simp, le_div_iff₀ (by positivity)]
      calc (136 * 10 ^ 5) * T ^ 15 * (6 * T) = 816 * 10 ^ 5 * T ^ 16 := by ring
        _ ≤ β := hβ'
    have hP : 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 := by
      gcongr; linarith
    calc 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)
        ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 * ((17 / 5) * T) :=
          mul_le_mul hP log_node_abs_le_sq hLogArgumentGeOne (by positivity)
      _ = (68 * 10 ^ 5) * N * (N * T ^ 7) := by ring
      _ ≤ (68 * 10 ^ 5) * N * (2 * T ^ 8 * T ^ 7) := by gcongr
      _ = N * ((136 * 10 ^ 5) * T ^ 15) := by ring
      _ ≤ N * ((1 / 6) * (β / T)) := mul_le_mul_of_nonneg_left hNormOrOrbitWitness hScalarNeZero.le
      _ = (1 / 6) * N * (β / T) := by ring
  have hSourceIndexRelation : β * (m * κ) ≤ (1 / 16) * (β / T) := by
    have h : m * κ ≤ 1 / (16 * T) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc β * (m * κ) ≤ β * (1 / (16 * T)) := mul_le_mul_of_nonneg_left h hStrictNondegeneracy.le
      _ = (1 / 16) * (β / T) := by field_simp
  have hDistanceTermLeSixteenth : √T' * (comparisonDistanceBound + shiftDistanceBound) ≤ (1 / 16) * (β / T) := by
    have hScaleGeTenPowTwenty : (20 : ℝ) ≤ T ^ 20 := le_trans (by linarith) (le_self_pow₀ hSummationOrLowerBound (by norm_num))
    have h1 : 20 * e' ≤ 1 / T' := by
      rw [hT'] at hBasisEmbeddingOrPos ⊢
      rw [le_div_iff₀ (by positivity)]
      calc 20 * e' * T ^ 20 ≤ 20 * ((T ^ 20) ^ 2)⁻¹ * T ^ 20 := by gcongr
        _ = 20 * (T ^ 20)⁻¹ := by field_simp
        _ ≤ T ^ 20 * (T ^ 20)⁻¹ := by gcongr
        _ = 1 := by field_simp
    have he1 : 20 * e' * β ≤ β / T' := by
      calc 20 * e' * β = β * (20 * e') := by ring
        _ ≤ β * (1 / T') := mul_le_mul_of_nonneg_left h1 hStrictNondegeneracy.le
        _ = β / T' := by ring
    have he'' : 20 * n * e' * β ≤ n * β / T' := by
      calc 20 * n * e' * β = (n * β) * (20 * e') := by ring
        _ ≤ (n * β) * (1 / T') := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = n * β / T' := by ring
    have hsum : comparisonDistanceBound + shiftDistanceBound ≤ (4 * n + 1) * β / T' := by
      have : (4 * n + 1) * β / T' = n * β / T' + β / T' + 2 * n * β / T' + n * β / T' := by ring
      linarith
    calc √T' * (comparisonDistanceBound + shiftDistanceBound) ≤ T ^ 10 * ((4 * n + 1) * β / T') := by
          rw [hSqrtOrPowerScaleRelation]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 * n + 1) * β / T ^ 10 := by rw [hT']; field_simp; try ring
      _ ≤ (T / 5) * β / T ^ 10 := by gcongr; linarith
      _ = (1 / 5) * (β / T) / T ^ 8 := by field_simp; try ring
      _ ≤ (1 / 5) * (β / T) / 100 := by
          gcongr
          calc (100 : ℝ) ≤ T := hT
            _ ≤ T ^ 8 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
      _ ≤ (1 / 16) * (β / T) := by
          have : 0 < β / T := div_pos hStrictNondegeneracy hTargetNonzero
          linarith
  have hFanoTermLeTwentieth : 2 * F * β * X ≤ (1 / 20) * (β / T) := by
    calc 2 * F * β * X ≤ 2 * (3 * (T ^ 3)⁻¹) * β * (T ^ 2 / 120) := by gcongr
      _ = (1 / 20) * (β / T) := by field_simp; try ring
  have h1 : N * (β * α - (β * (m * κ) + √T' * (comparisonDistanceBound + shiftDistanceBound) + 2 * F * β * X)) ≤
      N * ((31 / 120) * (β / T)) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 hScalarNeZero
  have h3 : β * α ≤ β * (13 / 30 / T) := by
    have : β * (13 / 30 / T) = (13 / 30) * (β / T) := by ring
    linarith
  have h4 := le_of_mul_le_mul_left h3 hStrictNondegeneracy
  calc α ≤ 13 / 30 / T := h4
    _ ≤ 1 / (2 * T) := by
        rw [div_le_div_iff₀ hTargetNonzero (by positivity)]
        nlinarith

end ShuktaAnalysis.Field.TowerPairingArithmetic
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem exists_uniform_indep_of_local (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (piHouseBound : ℝ)
    (law : HasIntegralBasisBounds b c) (he : 1 ≤ e) (hPiHouseBoundNonneg : 1 ≤ piHouseBound) (hπ : ∀ k, NumberField.house (π k : L) ≤ piHouseBound)
    (hu : c ^ 4 * piHouseBound ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * piHouseBound * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : DigitSampleSpace → Δ) (hLiftedUnitInputDef : Loc Z₀) :
    ∃ G : PrimePowerResidueTower b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.piHouseBound = piHouseBound ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.rCopies j ω, G.zCopies j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := Shukta.DigitFiltrations.exists_uniform_indep_of_local
    (((k : Fin n) → modularBasisCoordinates D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × modularBasisCoordinates D B₀ ×
      modularBasisCoordinates D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → modularBasisCoordinates D ((q₀ : ℕ) ^ (2 * e * n) * R') × modularBasisCoordinates D B₀)) hLiftedUnitInputDef
  let G : PrimePowerResidueTower b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, piHouseBound := piHouseBound, law := law,
      one_le_tower_exponent := he, one_le_pi_house_bound := hPiHouseBoundNonneg, pi_house_le_bound := hπ, le_u := hu, scaled_r_modulus_le_base := hB, prime_power_dvd_base := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      rCopies := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      zCopies := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      unitIntervalMeasure := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.rCopies j ω, G.zCopies j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end PrimePowerResidueTower
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.UniformizerSelection

variable {L : Type} [Field L] [NumberField L]

/-- Chooses an element of valuation one at the selected prime that avoids every other prime above the same rational prime. -/
theorem exists_uniformizer_avoiding_others (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (hPrimeIdealQ : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯 := by
  classical
  have hScalarSignOrAnnihilation : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.2.ne_zero
  have hI0 : Ideal.span {((q₀ : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmem : ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 →
      𝔯 ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset := by
    intro 𝔯 hPrimeFactorIdeal hr
    exact Multiset.mem_toFinset.2
      ((Ideal.mem_normalizedFactors_iff hI0).2 ⟨hPrimeFactorIdeal, (Ideal.span_singleton_le_iff_mem _).2 hr⟩)
  have hPrimeQNeBot : 𝔮 ≠ ⊥ := by
    rintro rfl
    exact hScalarSignOrAnnihilation ((Submodule.mem_bot _).1 hq)
  obtain ⟨π₀, hπ₀, hPiZeroNotMemSquare⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self 𝔮 hPrimeQNeBot hPrimeIdealQ.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((q₀ : ℕ) : 𝓞 L)})).toFinset) id
    (fun 𝔯 => if 𝔯 = 𝔮 then 2 else 1)
    (fun 𝔯 hPrimeFactorIdeal => UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 (Multiset.mem_toFinset.1 hPrimeFactorIdeal))
    (fun _ _ _ _ hij => hij)
    (fun 𝔯 => if (𝔯 : Ideal (𝓞 L)) = 𝔮 then π₀ else 1)
  have hChosenCongruentModSquare : y - π₀ ∈ 𝔮 ^ 2 := by simpa using hy 𝔮 (hmem 𝔮 hPrimeIdealQ hq)
  refine ⟨y, ?_, ?_, ?_⟩
  · have h1 : y - π₀ ∈ 𝔮 := Ideal.pow_le_self two_ne_zero hChosenCongruentModSquare
    simpa using 𝔮.add_mem h1 hπ₀
  · intro hy2
    exact hPiZeroNotMemSquare (by simpa using (𝔮 ^ 2).sub_mem hy2 hChosenCongruentModSquare)
  · intro 𝔯 hPrimeFactorIdeal hr hSideCondition hChosenMemOtherPrime
    have h1 : y - 1 ∈ 𝔯 := by simpa [hSideCondition] using hy 𝔯 (hmem 𝔯 hPrimeFactorIdeal hr)
    have h2 : (1 : 𝓞 L) ∈ 𝔯 := by simpa using 𝔯.sub_mem hChosenMemOtherPrime h1
    exact hPrimeFactorIdeal.ne_top ((Ideal.eq_top_iff_one _).2 h2)

end ShuktaAnalysis.Field.PrimePowerResidueTower.UniformizerSelection
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.PrimePowerResidueTower

namespace IdealPowerBounds
variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]

/-- Containment in a nonzero ideal follows from containment in every prime power containing that ideal. -/
theorem ideal_le_of_le_prime_powers {I J : Ideal R} (hI : I ≠ ⊥)
    (h : ∀ 𝔯 : Ideal R, 𝔯.IsPrime → 𝔯 ≠ ⊥ → ∀ m : ℕ, I ≤ 𝔯 ^ m → J ≤ 𝔯 ^ m) : J ≤ I := by
  classical
  rcases eq_or_ne J ⊥ with rfl | shift_scale_tendsto_atTop
  · exact bot_le
  rw [← Ideal.dvd_iff_le, UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI shift_scale_tendsto_atTop,
    Multiset.le_iff_count]
  intro 𝔯
  by_cases hPrimeFactorIdeal : 𝔯 ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hp : Prime 𝔯 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔯 hPrimeFactorIdeal
    have embeddedSlotRowEquiv := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI
    have hStepIndexFormula := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible shift_scale_tendsto_atTop
    rw [normalize_eq] at embeddedSlotRowEquiv hStepIndexFormula
    have h1 : 𝔯 ^ (UniqueFactorizationMonoid.normalizedFactors I).count 𝔯 ∣ I :=
      pow_dvd_of_le_emultiplicity (by rw [embeddedSlotRowEquiv])
    have h2 := h 𝔯 (Ideal.isPrime_of_prime hp) hp.ne_zero _ (Ideal.le_of_dvd h1)
    have h3 := le_emultiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 h2)
    rw [hStepIndexFormula] at h3
    exact_mod_cast h3
  · rw [Multiset.count_eq_zero.2 hPrimeFactorIdeal]
    exact Nat.zero_le _

theorem mem_pow_iff_le_span_emultiplicity {𝔯 : Ideal R} {x : R} {m : ℕ} :
    x ∈ 𝔯 ^ m ↔ (m : ℕ∞) ≤ emultiplicity 𝔯 (Ideal.span {x}) := by
  rw [← Ideal.dvd_span_singleton]
  exact ⟨le_emultiplicity_of_pow_dvd, pow_dvd_of_le_emultiplicity⟩

/-- Upper bounds on the orders of two factors give the corresponding upper bound on the order of their product. -/
theorem mul_not_mem_prime_pow_add_one {𝔯 : Ideal R} (hPrimeFactorIdeal : Prime 𝔯) {x y : R} {a b : ℕ}
    (hx : x ∉ 𝔯 ^ (a + 1)) (hy : y ∉ 𝔯 ^ (b + 1)) : x * y ∉ 𝔯 ^ (a + b + 1) := by
  rw [mem_pow_iff_le_span_emultiplicity] at hx hy ⊢
  rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hPrimeFactorIdeal]
  generalize emultiplicity 𝔯 (Ideal.span {x}) = u at hx ⊢
  generalize emultiplicity 𝔯 (Ideal.span {y}) = w at hy ⊢
  induction u using ENat.recTopCoe with
  | top => simp at hx
  | coe u =>
    induction w using ENat.recTopCoe with
    | top => simp at hy
    | coe w =>
      norm_cast at hx hy ⊢
      omega

/-- The order of a finite product at a prime ideal is bounded above by the sum of the individual order bounds. -/
theorem prod_not_mem_prime_pow_sum_add_one {ι : Type*} {𝔯 : Ideal R} (hPrimeFactorIdeal : Prime 𝔯) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∉ 𝔯 ^ (o i + 1)) : ∏ i ∈ s, f i ∉ 𝔯 ^ (∑ i ∈ s, o i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_add, pow_one]
    exact (Ideal.ne_top_iff_one 𝔯).1 (Ideal.isPrime_of_prime hPrimeFactorIdeal).ne_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_not_mem_prime_pow_add_one hPrimeFactorIdeal (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_mem_ideal_pow_sum {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (f : ι → R) (o : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ 𝔯 ^ o i) : ∏ i ∈ s, f i ∈ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod_ideals_le_pow_sum {ι : Type*} (𝔯 : Ideal R) (s : Finset ι) (Q : ι → Ideal R) (o : ι → ℕ)
    (h : ∀ i ∈ s, Q i ≤ 𝔯 ^ o i) : ∏ i ∈ s, Q i ≤ 𝔯 ^ (∑ i ∈ s, o i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mono (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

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
  set f : ℕ → 𝓞 L := fun k => s ^ k * ∏ j ∈ Finset.Ico k n, π j with hf
  set Q : ℕ → Ideal (𝓞 L) := fun j => if j = 0 then initialPrimeIdeal else laterPrimeIdeal with hQ
  have hmem : ∀ j < n, π j ∈ Q j ∧ π j ∉ Q j ^ 2 := by
    intro j hj
    by_cases h : j = 0
    · subst h; simpa [Q] using hπ₀
    · simpa [Q, h] using hπ₁ j (Nat.one_le_iff_ne_zero.2 h) hj
  have hout : ∀ j < n, ∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ Q j → π j ∉ 𝔯 := by
    intro j hj 𝔯 h1 h2 h3
    by_cases h : j = 0
    · subst h; exact hInitialPiAvoidOtherPrimes 𝔯 h1 h2 (by simpa [Q] using h3)
    · exact hLaterPiAvoidOtherPrimes j (Nat.one_le_iff_ne_zero.2 h) hj 𝔯 h1 h2 (by simpa [Q, h] using h3)
  have shift_scale_tendsto_atTop : Ideal.absNorm (∏ j ∈ Finset.range n, Q j) = (q₀ : ℕ) ^ n := by
    rw [map_prod, Finset.prod_congr rfl (g := fun _ => (q₀ : ℕ)) (fun j _ => by
      by_cases h : j = 0 <;> simp [Q, h, h₀, h₁])]
    simp
  have hScalarSignOrAnnihilation : ((q₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 q₀.prop.ne_zero
  have hStridePowerMemSpan : s ^ n ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hWeightedSumMemSpan : ∑ k ∈ Finset.range n, f k ∈ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} :=
    Ideal.subset_span (by simp)
  have hI : Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hStridePowerMemSpan
    exact pow_ne_zero _ (pow_ne_zero _ hScalarSignOrAnnihilation) hStridePowerMemSpan
  have hle : ∏ j ∈ Finset.range n, Q j ≤ Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n} := by
    refine ideal_le_of_le_prime_powers hI fun 𝔯 hPrimeFactorIdeal hSideCondition m hm => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hp : Prime 𝔯 := Ideal.prime_of_isPrime hSideCondition hPrimeFactorIdeal
    have hStridePowerMemPrime : s ^ n ∈ 𝔯 := Ideal.pow_le_self hm0.ne' (hm hStridePowerMemSpan)
    have hqr : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 := hPrimeFactorIdeal.mem_of_pow_mem _ (hPrimeFactorIdeal.mem_of_pow_mem _ hStridePowerMemPrime)
    set o : ℕ → ℕ := fun j => if 𝔯 = Q j then 1 else 0 with ho
    have hSourceIndexRelation : ∀ j, o j ≤ 1 := fun j => by by_cases h : 𝔯 = Q j <;> simp [o, h]
    have hTorsionOrPointwiseSum : ∀ j < n, π j ∈ 𝔯 ^ o j := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]; exact (hmem j hj).1
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have hnot : ∀ j < n, π j ∉ 𝔯 ^ (o j + 1) := fun j hj => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, h]; exact (hmem j hj).2
      · rw [show o j = 0 from if_neg h, zero_add, pow_one]; exact hout j hj 𝔯 hPrimeFactorIdeal hqr h
    have hIdealLeMaximalOrBound : ∀ j, Q j ≤ 𝔯 ^ o j := fun j => by
      by_cases h : 𝔯 = Q j
      · rw [show o j = 1 from if_pos h, pow_one, h]
      · rw [show o j = 0 from if_neg h, pow_zero, Ideal.one_eq_top]; exact le_top
    set V := ∑ j ∈ Finset.range n, o j with hV
    have hPointwiseTermControl : ∀ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := by
      intro k hk
      have hCastLower : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase hk)
      have hIndexBound : k < n := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      have hsk : s ^ k ∈ 𝔯 ^ (2 * e * k) := by
        rw [hs, ← pow_mul]; exact Ideal.pow_mem_pow hqr _
      have hP : ∏ j ∈ Finset.Ico k n, π j ∈ 𝔯 ^ (∑ j ∈ Finset.Ico k n, o j) :=
        prod_mem_ideal_pow_sum _ _ _ _ fun j hj => hTorsionOrPointwiseSum j (Finset.mem_Ico.1 hj).2
      have hsum : ∑ j ∈ Finset.range k, o j + ∑ j ∈ Finset.Ico k n, o j = V :=
        Finset.sum_range_add_sum_Ico _ hIndexBound.le
      have hk : ∑ j ∈ Finset.range k, o j ≤ k := by
        calc ∑ j ∈ Finset.range k, o j ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => hSourceIndexRelation j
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
      have hbe : ∑ k ∈ Finset.range n, f k ∈ 𝔯 ^ (V + 1) := Ideal.pow_le_pow_right hlt (hm hWeightedSumMemSpan)
      have hFunctionalEquationData : ∑ k ∈ (Finset.range n).erase 0, f k ∈ 𝔯 ^ (V + 1) := Ideal.sum_mem _ hPointwiseTermControl
      have h0 : f 0 ∈ 𝔯 ^ (V + 1) := by
        have := Ideal.sub_mem _ hbe hFunctionalEquationData
        rwa [← Finset.add_sum_erase _ f (Finset.mem_range.2 hn), add_sub_cancel_right] at this
      apply prod_not_mem_prime_pow_sum_add_one hp (Finset.range n) π o (fun j hj => hnot j (Finset.mem_range.1 hj))
      have hNonnegOrNonzero : f 0 = ∏ j ∈ Finset.range n, π j := by
        rw [hf]; simp only [pow_zero, one_mul]; rw [Finset.range_eq_Ico]
      rwa [hNonnegOrNonzero] at h0
    calc ∏ j ∈ Finset.range n, Q j ≤ 𝔯 ^ V := prod_ideals_le_pow_sum _ _ _ _ fun j _ => hIdealLeMaximalOrBound j
      _ ≤ 𝔯 ^ m := Ideal.pow_le_pow_right hExponentLeTotalOrder
  have hdvd : Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range n, f k, s ^ n}) ∣ (q₀ : ℕ) ^ n := by
    rw [← shift_scale_tendsto_atTop]; exact map_dvd _ (Ideal.dvd_iff_le.2 hle)
  exact Nat.le_of_dvd (pow_pos q₀.prop.pos _) hdvd

/-- Chooses a uniformizer avoiding the other primes above the rational prime with basis coordinate size below its square. -/
theorem exists_uniformizer_coord_lt_sq (b : Module.Basis D ℤ (𝓞 L)) (q₀ : Nat.Primes) (𝔮 : Ideal (𝓞 L)) (hPrimeIdealQ : 𝔮.IsPrime)
    (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      basisCoeffMaxAbs b π < (q₀ : ℕ) ^ 2 := by
  obtain ⟨π, h1, h2, h3⟩ := UniformizerSelection.exists_uniformizer_avoiding_others q₀ 𝔮 hPrimeIdealQ hq
  haveI : NeZero ((q₀ : ℕ) ^ 2) := ⟨pow_ne_zero _ q₀.prop.ne_zero⟩
  set π' := liftModularBasisVector b (reduceBasisCoords b ((q₀ : ℕ) ^ 2) π)
  have hd : π - π' ∈ Ideal.span {(((q₀ : ℕ) ^ 2 : ℕ) : 𝓞 L)} := by
    rw [← reduce_basis_coords_eq_zero_iff b, ← reduce_basis_coords_hom_apply b, map_sub, reduce_basis_coords_hom_apply, reduce_basis_coords_hom_apply, reduce_basis_coords_lift, sub_self]
  have hCastScaleNeZero : ∀ K : Ideal (𝓞 L), ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ K → π - π' ∈ K := fun K hK =>
    (Ideal.span_singleton_le_iff_mem K).2 (by rw [Nat.cast_pow]; exact hK) hd
  have hUpperEndpoint : ((q₀ : ℕ) : 𝓞 L) ^ 2 ∈ 𝔮 ^ 2 := Ideal.pow_mem_pow hq 2
  have hπ' : π' = π - (π - π') := by ring
  refine ⟨π', ?_, ?_, ?_, basis_max_coeff_lift_lt_modulus b _⟩
  · rw [hπ']; exact 𝔮.sub_mem h1 (Ideal.pow_le_self two_ne_zero (hCastScaleNeZero _ hUpperEndpoint))
  · intro h; exact h2 (by rw [show π = π' + (π - π') by ring]; exact Ideal.add_mem _ h (hCastScaleNeZero _ hUpperEndpoint))
  · intro 𝔯 hr hqr hSideCondition h
    exact h3 𝔯 hr hqr hSideCondition (by
      rw [show π = π' + (π - π') by ring]
      exact Ideal.add_mem _ h (hCastScaleNeZero _ (Ideal.pow_le_self two_ne_zero (Ideal.pow_mem_pow hqr 2))))

/-- Chooses a uniformizer avoiding the other primes above the rational prime with house bounded by the squared basis constant and prime. -/
theorem exists_uniformizer_house_le {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c) (q₀ : Nat.Primes)
    (𝔮 : Ideal (𝓞 L)) (hPrimeIdealQ : 𝔮.IsPrime) (hq : ((q₀ : ℕ) : 𝓞 L) ∈ 𝔮) :
    ∃ π : 𝓞 L, π ∈ 𝔮 ∧ π ∉ 𝔮 ^ 2 ∧
      (∀ 𝔯 : Ideal (𝓞 L), 𝔯.IsPrime → ((q₀ : ℕ) : 𝓞 L) ∈ 𝔯 → 𝔯 ≠ 𝔮 → π ∉ 𝔯) ∧
      NumberField.house (π : L) ≤ c ^ 2 * ((q₀ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨π, h1, h2, h3, h4⟩ := exists_uniformizer_coord_lt_sq b q₀ 𝔮 hPrimeIdealQ hq
  refine ⟨π, h1, h2, h3, (hb.house_le_sq_const_mul_max_coeff π).trans ?_⟩
  have : (basisCoeffMaxAbs b π : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4.le
  exact mul_le_mul_of_nonneg_left this (sq_nonneg c)

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction

/-- Chooses the tower exponent and terminal moduli meeting the size, divisibility and relative approximation requirements for the target modulus. -/
theorem exists_tower_moduli_near_target (q₀ : Nat.Primes) {R : ℕ} {T X W V d β : ℝ} {M : ℕ} (hR : 0 < R)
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
  have hUpperEndpoint : 2 ≤ q := q₀.2.two_le
  have hLowerEndpoint : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hex : ∃ e : ℕ, 1 ≤ e ∧ X ≤ (q : ℝ) ^ e := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X hLowerEndpoint
    exact ⟨n + 1, by omega, hn.le.trans (pow_le_pow_right₀ hLowerEndpoint.le (by omega))⟩
  obtain ⟨e, ⟨he1, hSeqDefectEq⟩, hMinimizerCondition⟩ : ∃ e : ℕ, (1 ≤ e ∧ X ≤ (q : ℝ) ^ e) ∧
      ∀ m < e, ¬ (1 ≤ m ∧ X ≤ (q : ℝ) ^ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hOneLeTMulX : 1 ≤ T * X := one_le_mul_of_one_le_of_one_le hT hX
  have hTMulXNonneg : 0 ≤ T * X := by linarith
  have hTimeScaleRelation : (q : ℝ) ^ e ≤ T * X := by
    rcases Nat.lt_or_ge e 2 with h | h
    · have he : e = 1 := by omega
      rw [he, pow_one]
      nlinarith
    · have hlt : (q : ℝ) ^ (e - 1) < X := by
        by_contra hc
        exact hMinimizerCondition (e - 1) (by omega) ⟨by omega, not_lt.mp hc⟩
      have hsplit : (q : ℝ) ^ e = (q : ℝ) * (q : ℝ) ^ (e - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul hq₀ hlt.le (by positivity) (by linarith)
  have hu1 : (1 : ℝ) ≤ (q : ℝ) ^ e := hX.trans hSeqDefectEq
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
  have hV0 : 0 ≤ V := by linarith
  have hGridRadiusPos : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (q : ℝ) ^ (2 * e * R) := by linarith
  have hWeightNonnegative : (0 : ℝ) ≤ (T * X) ^ (2 * R) := pow_nonneg hTMulXNonneg _
  have hPa : (T * X) ^ (2 * R) * (T * X) ^ (2 * R) ≤ (T * X) ^ (4 * R + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hOneLeTMulX (by omega)
  have hPb : (T * X) ^ (2 * R) * (T * X) ≤ (T * X) ^ (4 * R + 1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hOneLeTMulX (by omega)
  have hP0 : (0 : ℝ) ≤ (T * X) ^ (4 * R + 1) := pow_nonneg hTMulXNonneg _
  have hA : (q : ℝ) ^ (2 * e * R) * (V * ((q : ℝ) ^ (2 * e * R) * R')) ≤
      (T * X) ^ (4 * R + 1) * (W + 1) * V := by
    calc (q : ℝ) ^ (2 * e * R) * (V * ((q : ℝ) ^ (2 * e * R) * R'))
        = V * (((q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ (2 * e * R)) * R') := by ring
      _ ≤ V * (((T * X) ^ (2 * R) * (T * X) ^ (2 * R)) * (W + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hSP hSP hS0 hWeightNonnegative) hEnlargedCutoffUpper hGridRadiusPos (mul_nonneg hWeightNonnegative hWeightNonnegative)) hV0
      _ ≤ V * ((T * X) ^ (4 * R + 1) * (W + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPa (by linarith)) hV0
      _ = (T * X) ^ (4 * R + 1) * (W + 1) * V := by ring
  have hFirstIdentity : (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ (T * X) ^ (4 * R + 1) :=
    (mul_le_mul hSP hTimeScaleRelation (by linarith) hWeightNonnegative).trans hPb
  have hdb : (1 : ℝ) ≤ 4 * d * β := by nlinarith
  have hB : (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ (T * X) ^ (4 * R + 1) * (W + 1) * (4 * d * β) := by
    have h1 : (1 : ℝ) ≤ (W + 1) * (4 * d * β) := by nlinarith
    calc (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ (T * X) ^ (4 * R + 1) * 1 := by linarith
      _ ≤ (T * X) ^ (4 * R + 1) * ((W + 1) * (4 * d * β)) := mul_le_mul_of_nonneg_left h1 hP0
      _ = _ := by ring
  have hPointwiseFormula : (T * X) ^ (4 * R + 1) * (W + 1) * (V + 4 * d * β) =
      (T * X) ^ (4 * R + 1) * (W + 1) * V + (T * X) ^ (4 * R + 1) * (W + 1) * (4 * d * β) := by ring
  have hPositiveMargin : V * ((q : ℝ) ^ (2 * e * R) * R') ≤ (q : ℝ) ^ e * k := by
    have hTotalPositive : (0 : ℝ) < (q : ℝ) ^ (2 * e * R) := by linarith
    refine le_of_mul_le_mul_left ?_ hTotalPositive
    nlinarith
  have hOneLeVMulRModulus : (1 : ℝ) ≤ V * ((q : ℝ) ^ (2 * e * R) * R') := by
    have h1 : (1 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hRFactorPos
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * e * R) * R' := one_le_mul_of_one_le_of_one_le hS1 h1
    exact one_le_mul_of_one_le_of_one_le hV h2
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
    have h4 : 4 * d * β * (r : ℝ) ≤ 4 * d * β * ((q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e) :=
      mul_le_mul_of_nonneg_left hrR.le (by linarith)
    have hTowerSizeMainTermNonneg : 0 ≤ (T * X) ^ (4 * R + 1) * (W + 1) * V :=
      mul_nonneg (mul_nonneg hP0 (by linarith)) hV0
    have hdiff : (M : ℝ) - (q : ℝ) ^ (2 * e * R) * ((q : ℝ) ^ e * k) = r := by
      rw [hModulusDecomposition]; ring
    have h5 : 4 * d * β * ((q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e) ≤ 4 * d * β * (T * X) ^ (4 * R + 1) :=
      mul_le_mul_of_nonneg_left hFirstIdentity (by linarith)
    have hTerminalRelation : 4 * d * β * (T * X) ^ (4 * R + 1) ≤ (T * X) ^ (4 * R + 1) * (W + 1) * (4 * d * β) := by
      have h7 : 0 ≤ 4 * d * β * (T * X) ^ (4 * R + 1) := mul_nonneg (by linarith) hP0
      nlinarith
    rw [hdiff]
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction

/-- The initial scale growth bound guarantees enough room in the target modulus for the tower construction. -/
theorem tower_modulus_requirement_le_target {T β Y fieldConstant q d M : ℝ} {n R c₁ c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hY : 1 ≤ Y)
    (hRequiredLowerEstimate : 1 ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ T) (hLowerEndpoint : 1 ≤ q) (hq : q ≤ T) (hDerivedBoundOrVanishing : 1 ≤ d) (hd : d ≤ T) (hR : R ≤ n + 1)
    (hn : (n : ℝ) ≤ T) (hc : 120 * c₁ + 80 ≤ c) (hM : Y ^ n * (β * T) ^ (c * (n + 2)) ≤ M) :
    (T * ((T ^ 20) ^ c₁ * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) *
        (32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1) * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2) + 4 * d * β) ≤ M := by
  obtain ⟨B, hFirstTermDef⟩ : ∃ B : ℝ, B = β * T := ⟨_, rfl⟩
  rw [← hFirstTermDef] at hM
  have hScaleTLeBaseB : T ≤ B := by rw [hFirstTermDef]; nlinarith
  have hScaleLeBlockCount : β ≤ B := by rw [hFirstTermDef]; nlinarith
  have hHundredLeBaseB : 100 ≤ B := le_trans hT hScaleTLeBaseB
  have hB1 : 1 ≤ B := by linarith
  have hBasisConstantLeB : fieldConstant ≤ B := data_const_le_T.trans hScaleTLeBaseB
  have hModulusFactorRel : q ≤ B := hq.trans hScaleTLeBaseB
  have hChosenWitnessMem : d ≤ B := hd.trans hScaleTLeBaseB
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
  have hTowerLeadingPowerLe : (T * ((T ^ 20) ^ c₁ * (fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2)) * (8 * ((R : ℝ) + 1) * d * β))) ^ (4 * R + 1) ≤
      (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) :=
    (pow_le_pow_left₀ (by positivity) hModifiedTermAtOne _).trans (pow_le_pow_right₀ (one_le_pow₀ hB1) hE)
  have hBetaMulScaleGeOne : β * T ^ 20 ≤ B ^ 20 := by
    rw [hFirstTermDef, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by norm_num)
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
    have h0 : 0 ≤ 32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁ := by positivity
    calc 32 * ((R : ℝ) + 1) * d * β * Y ^ n * (β * T ^ 20) ^ c₁ + 1
        = Y ^ n * (32 * ((R : ℝ) + 1) * d * β * (β * T ^ 20) ^ c₁) + 1 := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 4) + Y ^ n := by gcongr
      _ = Y ^ n * (B ^ (20 * c₁ + 4) + 1) := by ring
      _ ≤ Y ^ n * B ^ (20 * c₁ + 5) := by gcongr
  have hFinalFactorLeBNinth : fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2) + 4 * d * β ≤ B ^ 9 := by
    have h1 : fieldConstant ^ 4 * (fieldConstant ^ 2 * q ^ 2) ≤ B ^ 4 * (B ^ 2 * B ^ 2) := by gcongr
    have h2 : 4 * d * β ≤ 4 * B * B := by gcongr
    have h3 : B ^ 2 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : B ^ 9 = B * B ^ 8 := by ring
    nlinarith
  have hPointwiseFormula : (20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9 ≤ c * (n + 2) := by
    have : (120 * c₁ + 80) * (n + 2) ≤ c * (n + 2) := Nat.mul_le_mul_right _ hc
    nlinarith
  calc _ ≤ (B ^ (20 * c₁ + 13)) ^ (5 * (n + 1)) * (Y ^ n * B ^ (20 * c₁ + 5)) * B ^ 9 := by
        gcongr
    _ = Y ^ n * B ^ ((20 * c₁ + 13) * (5 * (n + 1)) + (20 * c₁ + 5) + 9) := by ring
    _ ≤ Y ^ n * B ^ (c * (n + 2)) := by gcongr
    _ ≤ M := hM

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction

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
  have hScaleCompareLongRatio : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos hTargetNonzero k
  have hDenominatorCondition : (0 : ℝ) ≤ d := by linarith
  have hTermwiseComparison : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) hTargetNonzero.le]
  have ha0 : a ≠ 0 := by omega
  have hAuxiliaryGrowthCondition : T ^ a = T ^ (20 * ClassStatusCoordinate) * T ^ 5 := by rw [ha, pow_add]
  have hRealTermsNonneg : (100 : ℝ) ≤ T ^ (20 * ClassStatusCoordinate) := hT.trans (le_self_pow₀ hSummationOrLowerBound (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hDenominatorCondition (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) hDenominatorCondition
  have hStrongErrorFactorLeTPowFive : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT hTermwiseComparison (by norm_num) hTargetNonzero.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (hScaleCompareLongRatio 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hDenominatorCondition (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹ := by
    rw [hAuxiliaryGrowthCondition, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * ClassStatusCoordinate))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * ClassStatusCoordinate))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * ClassStatusCoordinate))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (hScaleCompareLongRatio 5)).2 hStrongErrorFactorLeTPowFive) (inv_nonneg.2 (hScaleCompareLongRatio _).le)
      _ = (T ^ (20 * ClassStatusCoordinate))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (hScaleCompareLongRatio a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * ClassStatusCoordinate))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * ClassStatusCoordinate))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hRealTermsNonneg
    linarith [h4, hX, hE]
  have hStrictNondegeneracy : 0 < β := by linarith
  have hBetaMulScaleGeOne : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ hSummationOrLowerBound
  have hBetaTimeProductSign : 0 < β * T := by linarith
  have hTimePowLeBetaTimePow : T ≤ β * T := le_mul_of_one_le_left hTargetNonzero.le hβ
  have hBetaMulTPowLeProductPow : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (hScaleCompareLongRatio a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg hStrictNondegeneracy.le (hScaleCompareLongRatio a).le) hBetaMulTPowLeProductPow _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hClearingFactorBound]; congr 1
  have hRequiredSideCondition : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos hStrictNondegeneracy (hScaleCompareLongRatio a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ hTargetNonzero.le hTimePowLeBetaTimePow a) (hScaleCompareLongRatio a).le (pow_pos hBetaTimeProductSign _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ hBetaMulScaleGeOne (by omega)
        _ ≤ Y := hDigitBaseLowerCapacity
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos hRequiredSideCondition (hScaleCompareLongRatio a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := hDigitCountMulLogYLe
      _ ≤ T ^ 20 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ busemannDistanceIntegrand := by
    intro Q hWeightNonnegative hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ hTargetNonzero.le hTimePowLeBetaTimePow 200)) hG hRequiredSideCondition.le (pow_pos hBetaTimeProductSign _).le
      _ = (β * T) ^ busemannDistanceIntegrand := by rw [← pow_add, hDigitEquivarianceCondition]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * fieldConstant * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * fieldConstant * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left data_const_le_T (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (hScaleCompareLongRatio 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (hScaleCompareLongRatio 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * fieldConstant * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (hScaleCompareLongRatio 20).le
  have hTerminalRelation : 50 * fieldConstant * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ busemannDistanceIntegrand :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)))
  have h7 : (50 * fieldConstant * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ busemannDistanceIntegrand := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * fieldConstant * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
  have hPositiveMargin : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have hAuxiliaryEstimate : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd hDenominatorCondition (by linarith)
        _ = 2 * T ^ 2 := by ring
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
  have hArithmeticRewrite : 100 * d ^ 2 * (T ^ (20 * ClassStatusCoordinate))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (hScaleCompareLongRatio 10).le
    have hSecondComparisonInequality : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hDenominatorCondition hd 2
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
          _ ≤ 1 * T ^ (20 * ClassStatusCoordinate) := by rw [one_mul]; exact hPow15LeErrorPower
  have hAuxiliaryNumericBound : (T ^ (20 * ClassStatusCoordinate))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (hScaleCompareLongRatio _) (pow_le_pow_right₀ hSummationOrLowerBound (by omega))
  exact ⟨h1, h2, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin, hArithmeticRewrite, hAuxiliaryNumericBound⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
open ShuktaAnalysis

/-- Establishes the capacity, error and ratio inequalities for the intermediate digit lift scale. -/
theorem lift_scale_ratio_and_power_bounds {T β Λ : ℝ} {a cH aH c : ℕ} (hHundredLeTime : 100 ≤ T) (hScalePowLeBeta : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (hClearingFactorBound : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (hProfileCoeffUpperBound : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hTargetNonzero : 0 < T := by linarith
  have hOneLeScale : 1 ≤ β := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hBetaMulScaleGeOne : 1 ≤ β * T := by nlinarith
  have hTimeExponentControl : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ hSummationOrLowerBound hm).trans hScalePowLeBeta
  have hAuxiliaryGrowthCondition : T ≤ T ^ a := le_self_pow₀ hSummationOrLowerBound (by omega)
  have hBetaMulTPowLeProductPow : β * T ^ a ≤ (β * T) ^ a := ResidueTowerConstruction.const_mul_pow_le_of_gap_bound hOneLeScale hTargetNonzero.le (by omega)
  have hOneLeBetaMulTPow : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le hOneLeScale (hSummationOrLowerBound.trans hAuxiliaryGrowthCondition)
  have hLiftGLeProductPow : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, hClearingFactorBound]; ring_nf
  have hLiftGMulTPowLe : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(hAuxiliaryGrowthCondition.trans (le_mul_of_one_le_left (by positivity) hOneLeScale)).trans (le_self_pow₀ hOneLeBetaMulTPow (by omega)),
    by rw [one_div]; exact inv_anti₀ hTargetNonzero hAuxiliaryGrowthCondition, ?_, ?_, hLiftGLeProductPow⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hTimeExponentControl _ hProfileCoeffUpperBound)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hBetaMulScaleGeOne hc
      _ ≤ Λ := hΛ

/-- Verifies the enlarged scale inequalities when its capacity is the maximum of the original capacity and a prescribed power. -/
theorem enlarged_scale_max_capacity_bounds {T β Λ G e : ℝ} {ClassStatusCoordinate busemannDistanceIntegrand c : ℕ} (hHundredLeTime : 100 ≤ T) (hScalePowLeBeta : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (hOverlatticeDef : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * ClassStatusCoordinate))⁻¹)
    (hDigitEquivarianceCondition : 20 ≤ busemannDistanceIntegrand) (hc : 20 * (busemannDistanceIntegrand + 20 * ClassStatusCoordinate) ≤ c) (hProfileCoeffUpperBound : 4 * (20 * ClassStatusCoordinate + 20) ≤ c) (hPlaneWeightPointwiseBound : 1 ≤ ClassStatusCoordinate) :
    T ^ 20 ≤ max G ((β * T) ^ busemannDistanceIntegrand) ∧ (T ^ (20 * ClassStatusCoordinate))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * ClassStatusCoordinate))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ busemannDistanceIntegrand) / (T ^ (20 * ClassStatusCoordinate))⁻¹) ^ 20 ≤ Λ := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hTargetNonzero : 0 < T := by linarith
  have hOneLeScale : 1 ≤ β := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hBetaMulScaleGeOne : 1 ≤ β * T := by nlinarith
  have hTPowTwentyPos : 0 < T ^ 20 := by positivity
  have hScaleTPowBound : T ^ 20 ≤ T ^ (20 * ClassStatusCoordinate) := pow_le_pow_right₀ hSummationOrLowerBound (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ hTPowTwentyPos hScaleTPowBound, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
      _ ≤ (β * T) ^ busemannDistanceIntegrand := pow_le_pow_right₀ hBetaMulScaleGeOne hDigitEquivarianceCondition
  · have h : ((T ^ (20 * ClassStatusCoordinate))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * ClassStatusCoordinate + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hSummationOrLowerBound hProfileCoeffUpperBound).trans hScalePowLeBeta)
  · rcases le_total G ((β * T) ^ busemannDistanceIntegrand) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * ClassStatusCoordinate) ≤ (β * T) ^ (20 * ClassStatusCoordinate) := by
        gcongr; exact le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
      calc ((β * T) ^ busemannDistanceIntegrand * T ^ (20 * ClassStatusCoordinate)) ^ 20 ≤ ((β * T) ^ busemannDistanceIntegrand * (β * T) ^ (20 * ClassStatusCoordinate)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (busemannDistanceIntegrand + 20 * ClassStatusCoordinate)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ hBetaMulScaleGeOne hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ hOverlatticeDef
      have hRequiredSideCondition : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hRequiredSideCondition he0 hee) 20

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
end

section
@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
open ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Bounds the dimension weighted logarithmic size of the tower modulus product by the twentieth power of the original scale. -/
theorem tower_log_size_le_T_pow_twenty {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c) {M : ℕ} {T d : ℝ} (hHundredLeTime : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.rModulus ≤ G.B₀) (log_node_abs_le_sq : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ T ^ 20 := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hBlockLeMaxIndex : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.rModulus ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [PrimePowerResidueTower.S, PrimePowerResidueTower.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.tower_base_pos G.prime_power_dvd_base).trans hBlockLeMaxIndex
    have h3 : G.rModulus ≤ M := hQR.trans hBlockLeMaxIndex
    calc G.S * G.u * G.B₀ * G.rModulus = (G.S * G.B₀) * G.u * G.rModulus := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.rModulus :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.tower_base_pos)
      (Nat.pos_of_ne_zero (NeZero.ne G.rModulus))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have hTerminalRelation := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [log_node_abs_le_sq]
  have hPositiveMargin : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, hHundredLeTime]
  have hArithmeticRewrite : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul hPositiveMargin (hTerminalRelation.trans h7) hArithmeticRewrite (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)

theorem input_modulus_le_initial {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.inputModulus k ≤ G.M 0 := by
  simp only [PrimePowerResidueTower.inputModulus, PrimePowerResidueTower.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem level_modulus_le_initial {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [PrimePowerResidueTower.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The set of filtrations fixed by the stabilizer of a given random variable and satisfying the replication bound. -/
def replicableFixedSet {Γ : Type} (Z : DigitSampleSpace → Γ) : Set h.W.M.F := {x | IsFixedOverVariable Z x ∧ IsNonpositiveOnFixedPoints x}

/-- The filtrations fixed by a common stabilizer and satisfying the replication bound obey the required closure properties. -/
theorem replicable_fixed_set_closure {Γ : Type} (Z : DigitSampleSpace → Γ) : IsBoxCone (replicableFixedSet h Z) := by
  refine ⟨⟨ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z, DigitCombination.replication_bound_zero⟩, fun c x hx => ⟨DigitFiltrationStabilizerProjection.stabilizer_fixed_smul hx.1 c,
    h.replication_bound_smul_box.2.2 c x hx.2⟩, fun x hx y hy => ⟨DigitFiltrationStabilizerProjection.stabilizer_fixed_box hx.1 hy.1, h.replication_bound_smul_box.2.1 x y hx.2 hy.2⟩⟩

/-- For independent inputs, squared distances of box sums add coordinatewise and box convolution distributes across the families. -/
theorem box_sum_dist_sq_and_box_of_indep {κ : Type} [Fintype κ] {Γ : κ → Type} {conditioningFamily : ∀ k, DigitSampleSpace → Γ k} (hX : IsIndependentDigitFamily conditioningFamily)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ replicableFixedSet h (conditioningFamily k)) (hx' : ∀ k, x' k ∈ replicableFixedSet h (conditioningFamily k)) :
    dist (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      finsetBoxFold Finset.univ x ⊞₂ finsetBoxFold Finset.univ x' = finsetBoxFold Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.extended_filtered_system_is_dense
  obtain ⟨-, hd, -, hb⟩ := finset_box_independent_cones (W := h.W) (Z' := fun _ : DigitSampleSpace => ()) hX
    (DigitProbability.indep_const_of_local (Loc.indexedSubspaceProduct hX.1)) (fun k => replicable_fixed_set_closure h (conditioningFamily k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)
  refine ⟨?_, hb⟩
  simpa using hd

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end

section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {conditioningFamily : ∀ k, DigitSampleSpace → Γ k}

namespace IndependentBoxSums

theorem is_closed_fixed_replication_locus {Γ' : Type} (Z : DigitSampleSpace → Γ') : IsBoxCone {x : h.W.M.F | IsFixedOverVariable Z x ∧ IsNonpositiveOnFixedPoints x} := by
  refine ⟨⟨ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z, ?_⟩, fun c x hx => ⟨DigitFiltrationStabilizerProjection.stabilizer_fixed_smul hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨DigitFiltrationStabilizerProjection.stabilizer_fixed_box hx.1 hy.1, h.toExt.replication_bound_smul_box.2.1 x y hx.2 hy.2⟩⟩
  exact (nonpositive_on_fixed_iff_proj_eq_zero (0 : h.W.M.F)).2 (by simpa using (h.toExt.invariant_projection_box_smul_rename 0 0 0 1).2.2.1)

/-- Finite box sums over independent inputs split squared distances and distribute over coordinatewise box sums on the fixed replication loci. -/
theorem dist_sq_and_box_finset_box_of_indep (hX : IsIndependentDigitFamily conditioningFamily) {x x' : κ → h.W.M.F} (hx : ∀ k, IsFixedOverVariable (conditioningFamily k) (x k) ∧ IsNonpositiveOnFixedPoints (x k))
    (hx' : ∀ k, IsFixedOverVariable (conditioningFamily k) (x' k) ∧ IsNonpositiveOnFixedPoints (x' k)) :
    dist (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      finsetBoxFold Finset.univ x ⊞₂ finsetBoxFold Finset.univ x' = finsetBoxFold Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.extended_filtered_system_is_dense
  obtain ⟨-, hd, -, hb⟩ := finset_box_independent_cones (W := h.W) (Z' := fun _ : DigitSampleSpace => ()) hX
    (DigitProbability.indep_const_of_local (Loc.indexedSubspaceProduct hX.1)) (fun k => is_closed_fixed_replication_locus h (conditioningFamily k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)
  exact ⟨by simpa using hd, hb⟩

end IndependentBoxSums

open IndependentBoxSums

theorem box_finset_boxes_of_indep (hX : IsIndependentDigitFamily conditioningFamily) (a b : κ → h.W.M.F) (ha : ∀ k, IsFixedOverVariable (conditioningFamily k) (a k) ∧ IsNonpositiveOnFixedPoints (a k))
    (hb : ∀ k, IsFixedOverVariable (conditioningFamily k) (b k) ∧ IsNonpositiveOnFixedPoints (b k)) :
    finsetBoxFold Finset.univ a ⊞₂ finsetBoxFold Finset.univ b = finsetBoxFold Finset.univ fun k => a k ⊞₂ b k := by
  exact (dist_sq_and_box_finset_box_of_indep h hX ha hb).2

theorem dist_sq_finset_box_of_indep (hX : IsIndependentDigitFamily conditioningFamily) (x x' : κ → h.W.M.F) (hx : ∀ k, IsFixedOverVariable (conditioningFamily k) (x k) ∧ IsNonpositiveOnFixedPoints (x k))
    (hx' : ∀ k, IsFixedOverVariable (conditioningFamily k) (x' k) ∧ IsNonpositiveOnFixedPoints (x' k)) :
    dist (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_sq_and_box_finset_box_of_indep h hX hx hx').1

theorem finset_box_partition_eq_joint {Δ : κ → Type} {V : ∀ k, DigitSampleSpace → Δ k} (hV : IsIndependentDigitFamily V) (hL : ∀ k, Loc (V k)) :
    finsetBoxFold Finset.univ (fun k => kernelPartitionFiltration h.W (V k)) = kernelPartitionFiltration h.W (fun ω k => V k ω) := by
  rw [← spliceConfig_one_eq_partitionFiltration h.W hV hL]
  simp [spliceConfig]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end

section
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

theorem submodule_realizations_equivariant (p : LiftedFiltration L) (γ : DigitRenamingGroup) (u t : h.W.M.F) :
    (h.toPlaceEmbedding p).b (γ • u) ((h.toPlaceEmbedding p).centeredFiltrationLift (γ • t)) = (h.toPlaceEmbedding p).b u ((h.toPlaceEmbedding p).centeredFiltrationLift t) := by
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, h.ultralimit_projection_equivariant p γ t, h.ultralimit_pairing_equivariant p γ u]

/-- Simultaneously transporting a prime local point family and a finitely generated filtration preserves the adjusted degree. -/
theorem adjusted_degree_smul_transport (ν : h.PrimeLocalPointFamily) (t : LiftedFiltration L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (t p))
    (γ : DigitRenamingGroup) {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) : h.localPointAdjustedFiltrationDegree (transportPrimeLocalPoints h ν t γ) (γ • y) = h.localPointAdjustedFiltrationDegree ν y := by
  have hH : h.numberFieldFiltrationDegree (γ • y) = h.numberFieldFiltrationDegree y := by
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact h.filtration_degree_renaming_eq γ hy
  have hs : ∑ p ∈ (transportPrimeLocalPoints h ν t γ).supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (γ • y) ((transportPrimeLocalPoints h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (transportPrimeLocalPoints h ν t γ).n p = (h.toPlaceEmbedding p).centeredFiltrationLift (γ • t p) from rfl, ht p hp, submodule_realizations_equivariant h p γ y (t p)]
  rw [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, hH, hs]

/-- Transporting a prime local point family by a coordinate action preserves its weighted sum of distances from the origin. -/
theorem local_point_radius_sum_transport (ν : h.PrimeLocalPointFamily) (t : LiftedFiltration L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (t p))
    (γ : DigitRenamingGroup) : h.weightedLocalPointDistance (transportPrimeLocalPoints h ν t γ) = h.weightedLocalPointDistance ν := by
  rw [NumberFieldLocalShuktaData.weightedLocalPointDistance, NumberFieldLocalShuktaData.weightedLocalPointDistance]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.localSubspaceAction p).actSpacePt γ ((h.toPlaceEmbedding p).centeredFiltrationLift (t p))) ShiftedLatticeFiltration.o = dist ((h.toPlaceEmbedding p).centeredFiltrationLift (t p)) ShiftedLatticeFiltration.o := by
    conv_lhs => rw [← (h.localSubspaceAction p).actSpacePt_origin_eq γ]
    exact ((h.localSubspaceAction p).actSpacePt_isometry γ).dist_eq _ _
  rw [show (transportPrimeLocalPoints h ν t γ).n p = (h.toPlaceEmbedding p).centeredFiltrationLift (γ • t p) from rfl, ht p hp, FilteredSubspaceSystem.smul_eq_act_on_filtration,
    h.ultralimit_projection_equivariant p γ (t p)]
  exact congrArg (fun r => h.normalizedPrimeLogWeight p * r) e

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

/-- A positive scaling of a centered filtration yields a local pairing bound in terms of its squared norm, cross pairing, and a quadratic error. -/
theorem b_box_smul_le_pairing_norm {x F : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hF : F.slopeMoment = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.centeredFiltrationLift (a • F)) ≤
      a * (ρ * radialNorm F ^ 2 + conePairing x F + radialNorm x ^ 2 / (2 * ρ)) := by
  have hm := v.total_valuation_eq_one
  have hRemainderCondition : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hApproximationLocalOrCentered : (x ⊞₂ ρ • F).slopeMoment = 0 := by
    rw [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, hx, hF]; simp
  have haM : (a • F).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, hF]; simp
  have hb := (le_abs_self _).trans (v.abs_busemann_le_norm_mul_dist (x ⊞₂ ρ • F) (v.centeredFiltrationLift (a • F)))
  rw [v.dist_centered_lift_origin] at hb
  set Y := radialNorm (x ⊞₂ ρ • F).centerBySlopeMoment with hPlaceScaleFamilyDef
  set N := radialNorm (a • F).centerBySlopeMoment with hDiscretizationSizeDef
  have hYStrict : 0 ≤ Y := radial_norm_nonneg _
  have hScalarNeZero : 0 ≤ N := radial_norm_nonneg _
  have hF0 : 0 ≤ radialNorm F := radial_norm_nonneg _
  have hSecondLowerBound : Y ^ 2 = radialNorm x ^ 2 + (ρ : ℝ) ^ 2 * radialNorm F ^ 2 + 2 * ρ * conePairing x F := by
    rw [hPlaceScaleFamilyDef, ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm, hApproximationLocalOrCentered, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * radialNorm F) ^ 2 := by
    rw [hDiscretizationSizeDef, ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm, haM, radial_norm_smul]; ring
  have haF : 0 ≤ (a : ℝ) * radialNorm F := mul_nonneg a.2 hF0
  have hN : N = a * radialNorm F := by
    nlinarith [sq_nonneg (N - a * radialNorm F), sq_nonneg (N + a * radialNorm F)]
  have key : Y * radialNorm F ≤ Y ^ 2 / (2 * ρ) + ρ * radialNorm F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * radialNorm F), hRemainderCondition]
  have heq : Y ^ 2 / (2 * ρ) + ρ * radialNorm F ^ 2 / 2 = ρ * radialNorm F ^ 2 + conePairing x F + radialNorm x ^ 2 / (2 * ρ) := by
    rw [hSecondLowerBound]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.centeredFiltrationLift (a • F)) ≤ Y * N := hb
    _ = a * (Y * radialNorm F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * radialNorm F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

/-- The local pairing between two scalings of a centered filtration is bounded below by the scaling product times its squared radial norm. -/
theorem smul_norm_sq_le_local_pairing {F : ValuedFiltration 𝔏} (hF : F.slopeMoment = 0) (ρ a : ℝ≥0) :
    a * ρ * radialNorm F ^ 2 ≤ v.b (ρ • F) (v.centeredFiltrationLift (a • F)) := by
  have hm := v.total_valuation_eq_one
  have h := (v.centered_lift_pairing_and_dist_bounds (ρ • F) (a • F)).1
  rw [ValuedFiltration.centered_innerProd_eq_sub_means hm, cone_pairing_smul_smul, cone_pairing_self, ValuedFiltration.slope_moment_smul, ValuedFiltration.slope_moment_smul, hF] at h
  nlinarith [h]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Coordinate actions move finitely supported filtrations to disjoint support sets while fixing their respective input variables. -/
theorem exists_disjoint_support_moves {Γ Δ : Type} {W₀ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} {I₀ J₀ : Finset RichIndex}
    (hMutIndepW : DependsOn W₀ (I₀ : Set RichIndex)) (hUniformInputOnReplicatedSupport : DependsOn Z (J₀ : Set RichIndex)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : HasFiniteRenamingSupport y) (hf : HasFiniteRenamingSupport f) (hS : HasFiniteRenamingSupport S) :
    ∃ (g g' : DigitRenamingGroup) (I J : Finset RichIndex), Disjoint I J ∧ renameDigits g W₀ = W₀ ∧ renameDigits g' Z = Z ∧
      IsFixedOffCoordinates I (g • y) ∧ IsFixedOffCoordinates I (g • f) ∧ IsFixedOffCoordinates J (g' • S) := by
  classical
  obtain ⟨firstApproximationSupport, hFirstFiniteSupport⟩ := hy
  obtain ⟨chosenWitnessBound, hKf⟩ := hf
  obtain ⟨compensatorSupport, hKernelSumGenerated⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := exists_fresh_digit_block_swap ((firstApproximationSupport ∪ chosenWitnessBound) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := exists_fresh_digit_block_swap (compensatorSupport \ J₀) (J₀ ∪ ((firstApproximationSupport ∪ chosenWitnessBound) ∩ I₀ ∪ I₁))
  have hK : (firstApproximationSupport ∪ chosenWitnessBound) ∩ I₀ ∪ (firstApproximationSupport ∪ chosenWitnessBound) \ I₀ = firstApproximationSupport ∪ chosenWitnessBound := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hCompensatorSupportPartition : compensatorSupport ∩ J₀ ∪ compensatorSupport \ J₀ = compensatorSupport := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((firstApproximationSupport ∪ chosenWitnessBound) ∩ I₀) ((firstApproximationSupport ∪ chosenWitnessBound) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (compensatorSupport ∩ J₀) (compensatorSupport \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (firstApproximationSupport ∪ chosenWitnessBound) ∩ I₀ ∪ I₁, compensatorSupport ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine DigitFiltrations.Renaming.rename_eq_of_disjoint_support hg.renaming.1 ?_ hMutIndepW
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine DigitFiltrations.Renaming.rename_eq_of_disjoint_support hg'.renaming.1 ?_ hUniformInputOnReplicatedSupport
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (hFirstFiniteSupport.mono (by rw [hK]; exact Finset.subset_union_left)).is_convergent_basis_average hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).is_convergent_basis_average hg hd
  · exact (hKernelSumGenerated.mono hCompensatorSupportPartition.symm.le).is_convergent_basis_average hg' hd'

theorem is_rat_smul_coord_perm {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : DigitRenamingGroup) : h.IsRat (g • y) R B := by
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]
  exact hy.actOnFiltration g

/-- The coordinate action preserves adjusted degree when it fixes representatives of every supported local point. -/
theorem adjusted_degree_smul_of_fixed_points (ν : h.PrimeLocalPointFamily) (t : LiftedFiltration L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (t p))
    (g : DigitRenamingGroup) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) :
    h.localPointAdjustedFiltrationDegree ν (g • y) = h.localPointAdjustedFiltrationDegree ν y := by
  have hs : ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.localSubspaceAction p).actSpacePt g ((h.toPlaceEmbedding p).centeredFiltrationLift (t p)) = (h.toPlaceEmbedding p).centeredFiltrationLift (t p) := by
      rw [← NumberFieldLocalShuktaData.ultralimit_projection_equivariant, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, hg p hp]
    have hb : (h.toPlaceEmbedding p).b (g • y) (ν.n p) = (h.toPlaceEmbedding p).b y (ν.n p) := by
      rw [ht p hp, FilteredSubspaceSystem.smul_eq_act_on_filtration]
      conv_lhs => rw [← key]
      exact NumberFieldLocalShuktaData.ultralimit_pairing_equivariant h p g y _
    rw [hb]
  have hh : h.numberFieldFiltrationDegree (g • y) = h.numberFieldFiltrationDegree y := by
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact h.toExt.filtration_degree_renaming_eq g hy
  unfold NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree
  rw [hh, hs]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem local_place_weight_nonneg (p : LiftedFiltration L) : 0 ≤ h.normalizedPrimeLogWeight p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem abs_slope_sub_le_of_defect_zero (p : LiftedFiltration L) (u u' : h.W.M.F) {n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X} (hn : (h.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0) :
    |(h.toPlaceEmbedding p).b u n - (h.toPlaceEmbedding p).b u' n| ≤ dist u u' * dist n ShiftedLatticeFiltration.o := by
  have key := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope u u').2.2.2.2 n ShiftedLatticeFiltration.o hn (h.toPlaceEmbedding p).defect_base_pow_eq_zero
  simp only [(h.toPlaceEmbedding p).filtration_busemann_slope_at_origin, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (ValuedFiltration.centered_dist_le_dist (h.toPlaceEmbedding p).total_valuation_eq_one u u') dist_nonneg)

theorem rank_bound_of_equivariant_arrow (ν : h.PrimeLocalPointFamily) (u u' : h.W.M.F) :
    |digitBoxSum ν u - digitBoxSum ν u'| ≤ dist u u' * h.weightedLocalPointDistance ν := by
  unfold digitBoxSum NumberFieldLocalShuktaData.weightedLocalPointDistance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := local_place_weight_nonneg h p
  calc |h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u (ν.n p) - h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u' (ν.n p)|
      = h.normalizedPrimeLogWeight p * |(h.toPlaceEmbedding p).b u (ν.n p) - (h.toPlaceEmbedding p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.normalizedPrimeLogWeight p * (dist u u' * dist (ν.n p) ShiftedLatticeFiltration.o) :=
        mul_le_mul_of_nonneg_left (abs_slope_sub_le_of_defect_zero h p u u' (ν.integerMatrixDegreeDefect p)) hw
    _ = dist u u' * (h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o) := by ring

theorem filtration_bound_of_equivariant_arrow (ν : h.PrimeLocalPointFamily) : 0 ≤ h.weightedLocalPointDistance ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (local_place_weight_nonneg h p) dist_nonneg

/-- The local pairing with a filtration carried by an independent input is nonnegative under the admissibility condition on the local representative. -/
theorem local_pairing_nonneg_of_indep {Γ Δ : Type} {W₀ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hW : Loc W₀) (integerNodeProjectiveConv : Loc Z)
    (hMainAuxIndep : Indep W₀ Z) {S t : h.W.M.F} (hS : IsNonpositiveOnFixedPoints S) (hProjectedIndep : IsFixedOverVariable Z S) (ht : IsNonpositiveOnFixedPoints t) (hLocalRepresentativeFixed : IsFixedOverVariable W₀ t)
    (htP : IsFiniteSupportFiltrationImage h t) (p : LiftedFiltration L) : 0 ≤ (h.toPlaceEmbedding p).b S ((h.toPlaceEmbedding p).centeredFiltrationLift t) := by
  haveI := h.extended_filtered_system_is_dense
  have h0 : conePairing t S = 0 := DigitFiltrations.pairing_eq_zero_of_indep hMainAuxIndep ht hLocalRepresentativeFixed hProjectedIndep
  have hc : conePairing S.centerBySlopeMoment t.centerBySlopeMoment = 0 := by
    rw [ValuedFiltration.centered_innerProd_eq_sub_means (h.toPlaceEmbedding p).total_valuation_eq_one, DigitFiltrations.IsNonpositiveOnFixedPoints.slopeMoment hS, cone_pairing_comm, h0]; ring
  exact hc ▸ ((h.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds S t).1

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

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
    exact hUnitIterateGap.trans this
  · intro ν
    have scalarExtensionGaloisAction := filtration_bound_of_equivariant_arrow h ν
    have hb := rank_bound_of_equivariant_arrow h ν w y₁
    have hDegreeOrRankCondition : h.localPointAdjustedFiltrationDegree ν w = h.numberFieldFiltrationDegree w - digitBoxSum ν w := rfl
    have hNormSqUpper : h.localPointAdjustedFiltrationDegree ν y₁ = h.numberFieldFiltrationDegree y₁ - digitBoxSum ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.weightedLocalPointDistance ν ≤ 2 * δ * h.weightedLocalPointDistance ν :=
      mul_le_mul_of_nonneg_right hTransportedMembership scalarExtensionGaloisAction
    have h2 : dist y₁ y * h.weightedLocalPointDistance ν ≤ (fieldConstant * radialNorm (projGloballyFixed y) + δ) * h.weightedLocalPointDistance ν :=
      mul_le_mul_of_nonneg_right hd₁ scalarExtensionGaloisAction
    have h3 := hFirstGrowthConstantNonneg ν
    rw [hDegreeOrRankCondition]
    nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open Classical in
theorem monotoneMajorant {fieldConstant : ℝ} {m0 : ℕ} (hL : UniformDegreeEstimates h fieldConstant m0) (ν : h.PrimeLocalPointFamily) {P₁ P₂ : Finset (LiftedFiltration L)}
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
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, digitBoxSum, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow

theorem node_pairing_errors_le_budget {fieldConstant R B B₁ κ : ℝ} (hc : 100 ≤ fieldConstant) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (hPackingWidthBound : κ ≤ 1) :
    fieldConstant + fieldConstant * (2 * fieldConstant * R + 4) * Real.log (2 * (2 * fieldConstant * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (fieldConstant * (4 * fieldConstant * R + 10) * Real.log (2 * (4 * fieldConstant * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (fieldConstant * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * fieldConstant ^ 3 * R * Real.log (100 * fieldConstant * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < fieldConstant := by linarith
  have hZeroCondition : 0 < R := by linarith
  have hcR : 100 ≤ fieldConstant * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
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
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have hScaleCubeLower : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have hFirstWitness : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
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
  have t1 : fieldConstant * (2 * fieldConstant * R + 4) * a1 ^ 2 ≤ fieldConstant * (2 * fieldConstant * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : fieldConstant * (4 * fieldConstant * R + 10) * a2 ≤ fieldConstant * (4 * fieldConstant * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have hSecondTriangleEstimate : fieldConstant * R * a3 ≤ fieldConstant * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (fieldConstant * R) ≤ fieldConstant * (fieldConstant * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have hFirstTriangleEstimate : fieldConstant * L ^ 2 * (10 * fieldConstant * R + 2 * R + 25) ≤ fieldConstant * L ^ 2 * (100 * fieldConstant ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, hSecondTriangleEstimate, hFirstTriangleEstimate]

/-- The accumulated grid approximation errors are bounded by ten times the degree constant times the sum of the two tolerances. -/
theorem combined_grid_errors_le {fieldConstant E κ δ : ℝ} (hc : 100 ≤ fieldConstant) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hAuxiliaryParameterBound : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((fieldConstant + 1) * E + 3 * δ) + (fieldConstant * E + 3 * δ) + 2 * ((fieldConstant + 1) * κ + 3 * δ) ≤
      10 * fieldConstant * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

namespace GridPlacementBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem clamped_grade_monotone {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] {y : ValuedFiltration 𝔏} {δ R S : ℝ} (hy : IsBoundedGridFiltration y δ R) (hRS : R ≤ S) :
    IsBoundedGridFiltration y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem local_place_weight_nonneg (p : LiftedFiltration L) : 0 ≤ h.normalizedPrimeLogWeight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem invariant_norm_le_add_dist {u v : h.W.M.F} (statusFlagWeight : IsNonpositiveOnFixedPoints v) : radialNorm (projGloballyFixed u) ≤ dist u v := by
  have hl := (CompleteCAT0Space.lipschitzWith_proj_closed_convex ((globally_fixed_is_closed_cone (X := h.W.M.F)).1.is_nonempty_closed_geodesic_convex (globally_fixed_is_closed_cone (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : projGloballyFixed v = 0 := (nonpositive_on_fixed_iff_proj_eq_zero v).mp statusFlagWeight
  unfold radialNorm
  rw [← h0]
  simpa [projGloballyFixed] using hl

theorem projection_comparison_le (x y : h.W.M.F) : radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := by
  have := dist_box_le_sum_dist x y (0 : h.W.M.F) 0
  simpa only [radialNorm, box_zero_right] using this

open Classical in
/-- A change of filtration increases a weighted local pairing sum by at most the distance bound times the weighted local point radii. -/
theorem weighted_local_pairing_sum_le_dist (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u (ν.n p) ≤
      ∑ p ∈ s, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u' (ν.n p) + D * ∑ p ∈ s, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.toPlaceEmbedding p).b u (ν.n p) - (h.toPlaceEmbedding p).b u' (ν.n p))
  have h2 := abs_slope_sub_le_of_defect_zero h p u u' (ν.integerMatrixDegreeDefect p)
  have h3 : dist u u' * dist (ν.n p) ShiftedLatticeFiltration.o ≤ D * dist (ν.n p) ShiftedLatticeFiltration.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.toPlaceEmbedding p).b u (ν.n p) ≤ (h.toPlaceEmbedding p).b u' (ν.n p) + D * dist (ν.n p) ShiftedLatticeFiltration.o := by linarith
  calc h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u (ν.n p)
      ≤ h.normalizedPrimeLogWeight p * ((h.toPlaceEmbedding p).b u' (ν.n p) + D * dist (ν.n p) ShiftedLatticeFiltration.o) :=
        mul_le_mul_of_nonneg_left h4 (local_place_weight_nonneg h p)
    _ = h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b u' (ν.n p) + D * (h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o) := by ring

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
  obtain ⟨S₁, hS₁, hRationalCompensatorFiniteSupport, hAuxScaleLeS⟩ := hFactorAdmissibility
  obtain ⟨f, hf, hff, hShiftedPartitionFixed⟩ := hFa
  have hc : 100 ≤ fieldConstant := hL.hundred
  have hc0 : 0 ≤ fieldConstant := by linarith
  obtain ⟨δ, hScaleLowerBoundDef⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := hScaleLowerBoundDef ▸ div_pos hκ hX
  have hGridStepTimesBudget : δ * (10 * (B + B₁ + 3)) = κ := by rw [hScaleLowerBoundDef]; field_simp
  have hAuxiliaryParameterBound : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have hGridStepLeBudgetRatio : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hSixGridStepsLe : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ fieldConstant * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', hActionFixesAuxiliary, hRenamedVariableEq, hMovedFirstSupport, hIf, hMatrixRightInverse⟩ := exists_disjoint_support_moves h hMutIndepW hUniformInputOnReplicatedSupport hIJ hyf hff hRationalCompensatorFiniteSupport
  have hy' := is_rat_smul_coord_perm h hy g
  have hf' := is_rat_smul_coord_perm h hf g
  have hMovedCompensatorRational := is_rat_smul_coord_perm h hS₁ g'
  obtain ⟨y₁, firstGridExtraSupport, hFirstExtraSupportDisjoint, hLeftFiltrationGenerated, my, hFirstGridEnlargedSupport, projectiveDenominator, second_degree_le, -, hFirstGridLocalDegreeBound⟩ := exists_grid_approx_with_fresh_support h hL (I₀ := J) hy' hMovedFirstSupport hδ hδ1 hR
  obtain ⟨f₁, supportedStagePairs, hTargetExtraSupportDisjoint, hOrthogonalConvolutionTerm, hFunctionMeasurable, hTargetGridEnlargedSupport, pf, hAugmentedMidpointDistLe, htf, -⟩ := exists_grid_approx_with_fresh_support h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, hInitialCompensatorFinite, hInitialCompensatorGrid, hInitialCompensatorPlacement, hInitialCompensatorDegreeLe, hInitialCompensatorGridAux⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := R + 2) hδ hMovedCompensatorRational.fin hMovedCompensatorRational.range (by linarith) hMatrixRightInverse
  have hSupportDisjointness : Disjoint (I ∪ firstGridExtraSupport ∪ supportedStagePairs) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', hFirstExtraSupportDisjoint⟩, hTargetExtraSupportDisjoint⟩
  obtain ⟨BucketPayloadArray, hPlacedCompensatorFinite, hPlacedCompensatorGrid, ⟨refinedBaseLiftPair, hBaseDigitSupport, hLiftedFamilyProp⟩, hGridCompensatorApproxDist, -, hRescaledTermFormula⟩ :=
    hL.stable_box_degree_approximation S₀ (2 * fieldConstant * R + 4) B κ δ J (I ∪ firstGridExtraSupport ∪ supportedStagePairs) hInitialCompensatorFinite (GridPlacementBounds.clamped_grade_monotone hInitialCompensatorGrid (by linarith))
      hInitialCompensatorPlacement (hInitialCompensatorDegreeLe.trans hMovedCompensatorRational.ht) hSupportDisjointness (by linarith) hB hκ hPackingWidthBound hδ hGridStepLeBudgetRatio
  have hFirstGridCombinedSupport : IsFixedOffCoordinates (I ∪ firstGridExtraSupport ∪ supportedStagePairs) y₁ :=
    hFirstGridEnlargedSupport.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hTargetGridCombinedSupport : IsFixedOffCoordinates (I ∪ firstGridExtraSupport ∪ supportedStagePairs) f₁ :=
    hTargetGridEnlargedSupport.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : IsFixedOffCoordinates (I ∪ firstGridExtraSupport ∪ supportedStagePairs) (y₁ ⊞₂ f₁) := (fixed_off_is_closed_cone _).1.box _ hFirstGridCombinedSupport _ hTargetGridCombinedSupport
  have fx : h.IsFinitelyGeneratedFiltration (y₁ ⊞₂ f₁) := h.toExt.pairing_add_inner_le_pairing_box hLeftFiltrationGenerated hOrthogonalConvolutionTerm
  have hParallelToSecondPair : IsBoundedGridFiltration (y₁ ⊞₂ f₁) δ (2 * fieldConstant * R + 4) := by
    have := IsBoundedGridFiltration.box hδ my hFunctionMeasurable
    rwa [show fieldConstant * R + 2 + (fieldConstant * R + 2) = 2 * fieldConstant * R + 4 by ring] at this
  have projectiveNumerator : radialNorm (projGloballyFixed (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.invariant_projection_box_smul_rename y₁ f₁ 0 1).2.1]
    linarith [GridPlacementBounds.projection_comparison_le h (projGloballyFixed y₁) (projGloballyFixed f₁)]
  have hCompensatorBoxComparison := hRescaledTermFormula (y₁ ⊞₂ f₁) fx hParallelToSecondPair hxI projectiveNumerator
  have hProductEstimate : (BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁ = BucketPayloadArray ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : IsFixedOffCoordinates refinedBaseLiftPair (0 : h.W.M.F) := fun g _ _ _ => digit_smul_zero g
    have := (h.toExt.box_pairing_identities_disjoint_support refinedBaseLiftPair (I ∪ firstGridExtraSupport ∪ supportedStagePairs) hLiftedFamilyProp BucketPayloadArray 0 y₁ f₁ hBaseDigitSupport h0 hFirstGridCombinedSupport hTargetGridCombinedSupport).1
    simpa only [box_zero_left, box_zero_right] using this
  have hchain := monotoneMajorant h hL ν hdisj hsupp
    (m := fieldConstant + fieldConstant * (2 * fieldConstant * R + 4) * Real.log (2 * (2 * fieldConstant * R + 4) / δ) ^ 2)
    (R₁ := 4 * fieldConstant * R + 10) hδ (by linarith) hPlacedCompensatorFinite hLeftFiltrationGenerated hOrthogonalConvolutionTerm (h.toExt.pairing_add_inner_le_pairing_box hPlacedCompensatorFinite hLeftFiltrationGenerated)
    (GridPlacementBounds.clamped_grade_monotone hPlacedCompensatorGrid (by linarith)) (GridPlacementBounds.clamped_grade_monotone my (by linarith))
    (GridPlacementBounds.clamped_grade_monotone hFunctionMeasurable (by linarith))
    (GridPlacementBounds.clamped_grade_monotone (IsBoundedGridFiltration.box hδ hPlacedCompensatorGrid my) (by linarith)) (by rw [hProductEstimate]; linarith)
  have hMovedApproximationEq : g • ŷ = ŷ := hMainApproxFixedByInput g hActionFixesAuxiliary
  have hBaseFixedBySmul : g' • S = S := hProjectedIndep g' hRenamedVariableEq
  have hJointlyIndepLAndW : g • (ρ • F') = ρ • F' := by rw [smul_comm, hTargetFixedByMainInput g hActionFixesAuxiliary]
  have hMainRationalDefectLe : radialNorm (projGloballyFixed y) ≤ E := (GridPlacementBounds.invariant_norm_le_add_dist h hMainApproxReplicationBound).trans hMainApproximationDist
  have hMovedMainRationalDefectLe : radialNorm (projGloballyFixed (g • y)) ≤ E := by rw [(global_proj_invariant_under_smul g y).1]; exact hMainRationalDefectLe
  have hNoiseModulusLeOriginalOrAdmissible : IsNonpositiveOnFixedPoints (ρ • F') := hTargetReplicationBound.smul ρ
  have hTargetRationalDefectLe : radialNorm (projGloballyFixed f) ≤ κ := (GridPlacementBounds.invariant_norm_le_add_dist h hNoiseModulusLeOriginalOrAdmissible).trans hShiftedPartitionFixed
  have hMovedTargetRationalDefectLe : radialNorm (projGloballyFixed (g • f)) ≤ κ := by rw [(global_proj_invariant_under_smul g f).1]; exact hTargetRationalDefectLe
  have hCompensatorGridDist : dist BucketPayloadArray S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [hBaseFixedBySmul]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle BucketPayloadArray S₀ S, dist_triangle S₀ (g' • S₁) S]
  have hMainGridDist : dist y₁ ŷ ≤ (fieldConstant + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [hMovedApproximationEq]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left hMovedMainRationalDefectLe hc0]
  have hTargetGridDist : dist f₁ (ρ • F') ≤ (fieldConstant + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [hJointlyIndepLAndW]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left hMovedTargetRationalDefectLe hc0]
  have hCompensatedFirstGridDist : dist (BucketPayloadArray ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((fieldConstant + 1) * E + 3 * δ) := by
    rw [cone_box_comm ŷ S]; linarith [dist_box_le_sum_dist BucketPayloadArray y₁ S ŷ]
  have hTripleBoxApproxDist : dist ((BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((fieldConstant + 1) * E + 3 * δ)) + ((fieldConstant + 1) * κ + 3 * δ) := by
    linarith [dist_box_le_sum_dist (BucketPayloadArray ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have hTargetNonzero : 0 ≤ h.weightedLocalPointDistance ν := filtration_bound_of_equivariant_arrow h ν
  have hT : h.weightedLocalPointDistance ν = (∑ p ∈ P₁, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o) +
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o := by
    rw [NumberFieldLocalShuktaData.weightedLocalPointDistance, hsupp, Finset.sum_union hdisj]
  have hFirstPrimeRadiusSumNonneg : 0 ≤ ∑ p ∈ P₁, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (GridPlacementBounds.local_place_weight_nonneg h p) dist_nonneg
  have hAssemblyScalePos : 0 ≤ ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (GridPlacementBounds.local_place_weight_nonneg h p) dist_nonneg
  have hDiagonalOrDecayFormula : h.localPointAdjustedFiltrationDegree ν (g • y) = h.localPointAdjustedFiltrationDegree ν y :=
    adjusted_degree_smul_of_fixed_points h ν t hn g (fun p hp => (ht p hp).2.2 g hActionFixesAuxiliary) hy.fin
  have hFirstGridAdjustedDegreeLe : h.localPointAdjustedFiltrationDegree ν y₁ ≤ U + fieldConstant * R * Real.log (2 * R / δ) + (fieldConstant * E + 3 * δ) * h.weightedLocalPointDistance ν := by
    have h1 := hFirstGridLocalDegreeBound ν
    have h2 : (fieldConstant * radialNorm (projGloballyFixed (g • y)) + 3 * δ) * h.weightedLocalPointDistance ν ≤ (fieldConstant * E + 3 * δ) * h.weightedLocalPointDistance ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hMovedMainRationalDefectLe hc0]) hTargetNonzero
    linarith
  have hWitnessFirstCondition : 0 ≤ digitBoxSum ν S := by
    unfold digitBoxSum
    refine Finset.sum_nonneg fun p hp => mul_nonneg (GridPlacementBounds.local_place_weight_nonneg h p) ?_
    rw [hn p hp]
    exact local_pairing_nonneg_of_indep h hW integerNodeProjectiveConv hMainAuxIndep hAggregateConstructionBound hProjectedIndep (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have hGridCompensatorPairingLower : digitBoxSum ν S - (2 * κ + 2 * δ) * h.weightedLocalPointDistance ν ≤ digitBoxSum ν BucketPayloadArray := by
    have h1 := rank_bound_of_equivariant_arrow h ν BucketPayloadArray S
    have h2 := neg_abs_le (digitBoxSum ν BucketPayloadArray - digitBoxSum ν S)
    have h3 : dist BucketPayloadArray S * h.weightedLocalPointDistance ν ≤ (2 * κ + 2 * δ) * h.weightedLocalPointDistance ν :=
      mul_le_mul_of_nonneg_right hCompensatorGridDist hTargetNonzero
    linarith
  have hP1 := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν P₁ (BucketPayloadArray ⊞₂ y₁) (ŷ ⊞₂ S) hCompensatedFirstGridDist
  have hP2 := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν P₂ ((BucketPayloadArray ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') hTripleBoxApproxDist
  have hGrowthComparison := GridPlacementBounds.weighted_local_pairing_sum_le_dist h ν P₂ (ρ • F') f₁ (D := (fieldConstant + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact hTargetGridDist)
  have hIntegratedFormula : (ŷ ⊞₂ S).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hMainApproximationCentered, hS0, add_zero]
  have hDepthLogPrimeBudget : ∀ p ∈ P₂, ν.n p = (h.toPlaceEmbedding p).centeredFiltrationLift (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have hSecondPrimeBoxPairingUpper : ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (ρ * radialNorm F' ^ 2 + conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (GridPlacementBounds.local_place_weight_nonneg h p)
    rw [hDepthLogPrimeBudget p hp]
    exact b_box_smul_le_pairing_norm (h.toPlaceEmbedding p) hIntegratedFormula hTargetFiltrationCentered hρ a
  have hSecondPrimeScaledNormLower : ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * ρ * radialNorm F' ^ 2) ≤
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (GridPlacementBounds.local_place_weight_nonneg h p)
    rw [hDepthLogPrimeBudget p hp]
    exact smul_norm_sq_le_local_pairing (h.toPlaceEmbedding p) hTargetFiltrationCentered ρ a
  have hsub : ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (ρ * radialNorm F' ^ 2 + conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * ρ * radialNorm F' ^ 2) =
      ∑ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hLogHeightProductLe := node_pairing_errors_le_budget hc hR hB hB₁ hκ hPackingWidthBound
  rw [← hScaleLowerBoundDef] at hLogHeightProductLe
  have hBasisCoordinateEstimate := combined_grid_errors_le hc hE hκ hδ.le hAuxiliaryParameterBound
  have hScaleProductEstimate := mul_le_mul_of_nonneg_right hBasisCoordinateEstimate hTargetNonzero
  have hSmallErrorBudget : 0 ≤ ((fieldConstant + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o :=
    mul_nonneg (by positivity) hFirstPrimeRadiusSumNonneg
  rw [hT] at hScaleProductEstimate hGridCompensatorPairingLower hFirstGridAdjustedDegreeLe ⊢
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) : HasFiniteRenamingSupport y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset RichIndex, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact exists_finite_support_of_generated (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, supported_filtration_of_steps fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact RankedSubspaceSystem.generated_subspace_closure_mono (generating_steps_mono_support (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (RankedSubspaceSystem.generated_subspace_mem_closure (hf _ hm))

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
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
  obtain ⟨g, I₀, J₀, hIJ, hMutIndepW, hUniformInputOnReplicatedSupport⟩ := StabilizerProjection.exists_disjoint_support_realization hMainAuxIndep
  have hNormPreservation : ∀ x : h.W.M.F, radialNorm (g • x) = radialNorm x := fun x => by
    unfold radialNorm
    conv_lhs => rw [← digit_smul_zero g]
    exact _root_.dist_smul g x 0
  have hPrimePointMap : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ HasFiniteRenamingSupport (g • x) := fun hx =>
    ⟨is_rat_smul_coord_perm h hx g, Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness (is_rat_smul_coord_perm h hx g).fin⟩
  have hPointwiseRewrite : ∀ p ∈ ν.supp, IsNonpositiveOnFixedPoints (g • t p) ∧ IsFiniteSupportFiltrationImage h (g • t p) ∧ IsFixedOverVariable (renameDigits g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (smul_realization_eq_realization_move (W := h.W) g hx).symm
  have hSecondPrimeFamilyFormula : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have hCompensatorRationalApprox : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ HasFiniteRenamingSupport S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := hFactorAdmissibility
    exact ⟨g • S₁, (hPrimePointMap h1).1, (hPrimePointMap h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have hMovedTargetRationalApprox : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ HasFiniteRenamingSupport f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (hPrimePointMap h1).1, (hPrimePointMap h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := adjusted_degree_bound_disjoint_support h hL (hW.renameDigits g) (integerNodeProjectiveConv.renameDigits g) (hMainAuxIndep.renameDigits g) hMutIndepW hUniformInputOnReplicatedSupport hIJ (transportPrimeLocalPoints h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) hPointwiseRewrite hSecondPrimeFamilyFormula ((law_mean_invariant_under_action g F').2.trans hTargetFiltrationCentered) (hTargetReplicationBound.g g)
    (hTargetFixedByMainInput.smul g) ((hNormPreservation F').trans_le hΛ) (hPrimePointMap hy).1 (hPrimePointMap hy).2 ((_root_.dist_smul g y ŷ).trans_le hMainApproximationDist)
    (hMainApproxReplicationBound.g g) ((law_mean_invariant_under_action g ŷ).2.trans hMainApproximationCentered) (hMainApproxFixedByInput.smul g) ((adjusted_degree_smul_transport h ν t hn g hy.fin).trans_le hU)
    (hAggregateConstructionBound.g g) ((law_mean_invariant_under_action g S).2.trans hS0) (hProjectedIndep.smul g) hCompensatorRationalApprox hMovedTargetRationalApprox hR hB hB₁ hE hκ hPackingWidthBound hρ
  have e1 : ∀ p ∈ P₁, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (g • ŷ ⊞₂ g • S) ((transportPrimeLocalPoints h ν t g).n p) =
      h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← smul_box_eq]
    show _ * (h.toPlaceEmbedding p).b (g • (ŷ ⊞₂ S)) ((h.toPlaceEmbedding p).centeredFiltrationLift (g • t p)) = _
    rw [submodule_realizations_equivariant, hn p hp']
  have e2 : ∀ p ∈ P₂, h.normalizedPrimeLogWeight p * (a * (conePairing (g • ŷ ⊞₂ g • S) (g • F') + radialNorm (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.normalizedPrimeLogWeight p * (a * (conePairing (ŷ ⊞₂ S) F' + radialNorm (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← smul_box_eq, pairing_smul_eq, hNormPreservation]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, local_point_radius_sum_transport h ν t hn g] at key
  exact key

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.EquivariantRankArrow
end
end
end

section
@[expose] public section

open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis

namespace ValuationPairingTelescoping

theorem one_sub_mul_exp_sub_one_le {η : ℝ} (hη : η < 1) : (1 - η) * (Real.exp η - 1) ≤ η := by
  have hpos := Real.exp_pos η
  have h := Real.add_one_le_exp (-η)
  rw [Real.exp_neg] at h
  have h1 : (-η + 1) * Real.exp η ≤ (Real.exp η)⁻¹ * Real.exp η :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne', neg_add_eq_sub] at h1
  have h2 : (1 - η) * (Real.exp η - 1) = (1 - η) * Real.exp η - (1 - η) := by ring
  linarith

theorem telescope (g : IsScaledIntegral) {m n : ℕ} (hmn : m ≤ n) :
    (1 - g.η) * (g.β * Real.exp (n * g.η) - g.β * Real.exp (m * g.η)) ≤
      ∑ i ∈ Finset.Ico m n, g.η * (g.β * Real.exp (i * g.η)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have hE : Real.exp (((n + 1 : ℕ) : ℝ) * g.η) = Real.exp (n * g.η) * Real.exp g.η := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hPrimaryStepRepresentation := one_sub_mul_exp_sub_one_le (η := g.η) (by linarith [g.log_step_le_one_fiftieth])
    have hB : 0 < g.β * Real.exp (n * g.η) := mul_pos g.base_scale_pos (Real.exp_pos _)
    have h3 : (1 - g.η) * (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η) - g.β * Real.exp (n * g.η)) =
        (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) := by rw [hE]; ring
    have h4 : (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) ≤
        (g.β * Real.exp (n * g.η)) * g.η := mul_le_mul_of_nonneg_left hPrimaryStepRepresentation hB.le
    nlinarith

theorem valuation_pairing_eq_prime_factor_sum (g : IsScaledIntegral) {iA tileEnd : ℕ} (htA : tileEnd ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (tileEnd * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (tileEnd * g.η) ≤ a₂) :
    (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (g.β * Real.exp (tileEnd * g.η)) a₂ Q =
      ∑ i ∈ Finset.Ico iA tileEnd, g.η * (g.β * Real.exp (i * g.η)) := by
  have hGridIntervalEqFilteredRange : Finset.Ico iA tileEnd = (Finset.range g.K).filter (fun i => iA ≤ i ∧ i < tileEnd) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [hGridIntervalEqFilteredRange, StepBoxUnion.valuationFiltrationPairingSum, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have htop : 0 < g.β * Real.exp (tileEnd * g.η) := mul_pos g.base_scale_pos (Real.exp_pos _)
  have ha0 : 0 ≤ a₂ := le_trans htop.le ha
  by_cases hA : iA ≤ i ∧ i < tileEnd
  · have hmono : g.β * Real.exp (iA * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.1) g.log_step_pos.le)) g.base_scale_pos.le
    have hGridHeightLeTerminal : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (tileEnd * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.2.le) g.log_step_pos.le)) g.base_scale_pos.le
    have hFiltrationUltralimitSpec : 3 * (g.β * Real.exp (tileEnd * g.η)) / (Q : ℝ) ≤ g.β * Real.exp (i * g.η) := by
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp only [Nat.cast_zero, div_zero]; exact (mul_pos g.base_scale_pos (Real.exp_pos _)).le
      · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
        rw [div_le_iff₀ hQ']
        nlinarith
    rw [if_pos hFiltrationUltralimitSpec, if_pos hA]
    simp only [IsScaledIntegral.intervalBlockBox, if_pos hA, Nat.cast_one, one_mul, NNReal.coe_one, mul_one]
    rw [min_eq_left (le_trans hGridHeightLeTerminal ha)]
  · rw [if_neg hA]
    split_ifs
    · simp only [IsScaledIntegral.intervalBlockBox, if_neg hA, Nat.cast_zero, zero_mul, min_eq_left ha0, mul_zero]
    · rfl

end ValuationPairingTelescoping

/-- The valuation pairing sum on a consecutive grid interval is nonnegative and dominates the exponential span times one minus the mesh. -/
theorem exp_span_le_valuation_pairing_sum (g : IsScaledIntegral) {iA tileEnd : ℕ} (htA : tileEnd ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (tileEnd * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (tileEnd * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (tileEnd * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (g.β * Real.exp (tileEnd * g.η)) a₂ Q ∧
      0 ≤ (g.intervalBlockBox iA tileEnd).valuationFiltrationPairingSum (g.β * Real.exp (tileEnd * g.η)) a₂ Q := by
  rw [ValuationPairingTelescoping.valuation_pairing_eq_prime_factor_sum g htA h3 ha]
  refine ⟨?_, Finset.sum_nonneg fun i _ => ?_⟩
  · rcases le_total iA tileEnd with h | h
    · exact ValuationPairingTelescoping.telescope g h
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have hle : g.β * Real.exp (tileEnd * g.η) ≤ g.β * Real.exp (iA * g.η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.log_step_pos.le)) g.base_scale_pos.le
      have h1 : 0 ≤ 1 - g.η := by linarith [g.log_step_le_one_fiftieth]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  · exact mul_nonneg g.log_step_pos.le (mul_nonneg g.base_scale_pos.le (Real.exp_pos _).le)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.LargePrimeCostBounds

theorem exponent_cost_le_of_product_bound {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem node_pairing_errors_le_budget {T β N R G' windowUpperNNReal IndicatorTermIndex B₁ B₂ fieldConstant : ℝ} {c c₁ cChain k : ℕ}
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
  have hSummationOrLowerBound : (1:ℝ) ≤ T := by linarith
  have hTargetNonzero : (0:ℝ) ≤ T := by linarith
  have hOneLeScale : (1:ℝ) ≤ β := le_trans (one_le_pow₀ hSummationOrLowerBound) hβ
  have hStrictNondegeneracy : (0:ℝ) ≤ β := by linarith
  have hZeroCondition : (0:ℝ) ≤ R := by linarith
  have hScalarNeZero : (0:ℝ) ≤ N := by linarith
  have hUniformConstantNonneg : (0:ℝ) ≤ fieldConstant := by linarith
  have hWindowRadiusNonneg : (0:ℝ) ≤ windowUpperNNReal := by linarith
  have hInitialCapacityNonneg : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, hNormNonzeroOrSign⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have hDepthLeExponentProduct : k + 2 ≤ M0 := by rw [hNormNonzeroOrSign]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have hMatrixOrScaleLowerRelation : 1 ≤ T ^ M0 := one_le_pow₀ hSummationOrLowerBound
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le hMatrixOrScaleLowerRelation hR
  have hg0 : 0 ≤ g := by linarith
  have hAuxiliaryTagCardBound : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ hSummationOrLowerBound hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have hRadiusLeCostBase : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left hZeroCondition hMatrixOrScaleLowerRelation
  have hScaleLeCostBase : T ≤ g := by simpa using hAuxiliaryTagCardBound 1 (by omega)
  have hCostBaseGeHundred : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := hAuxiliaryTagCardBound 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have hCostBasePowersGeOne : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ hSummationOrLowerBound
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have hGoodCardSplit : N ≤ g := hN'.trans (hAuxiliaryTagCardBound _ (by omega))
  have hScaleGeTenPowTwenty : T ^ 20 ≤ g := hAuxiliaryTagCardBound 20 (by omega)
  have hFirstLowerBound : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le hOneLeScale hInitialCapacityGeOne
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (β * G') := Real.log_nonneg hFirstLowerBound
  have hCoordinateCountBound : Real.log (β * G') ≤ g := hG'.trans hScaleGeTenPowTwenty
  have hReplicatedRadiusLeCostBaseCube : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ cChain ≤ g ^ (21 * cChain + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ cChain ≤ g ^ (4 * cChain) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 cChain
    have h3 : g ^ (4 * cChain + 1) = g ^ (4 * cChain) * g := pow_succ _ _
    have h4 := hgp (4 * cChain + 1) (21 * cChain + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * cChain))
    linarith
  have hScaledErrorComparison : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have hFactorLeScale : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ hSummationOrLowerBound (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) hFactorLeScale _
        _ = (T ^ M0) ^ 2 := by rw [hNormNonzeroOrSign]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (hAuxiliaryTagCardBound M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * cChain + 131) := hScaledErrorComparison.trans (hgp _ _ (by omega))
  have hGrowthComparison : (N * R * T ^ 20) ^ cChain ≤ g ^ (3 * cChain) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hReplicatedRadiusLeCostBaseCube cChain
  have hWindowRadiusPowerUpper : windowUpperNNReal ≤ g ^ (3 * cChain + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ hSummationOrLowerBound (by rw [hNormNonzeroOrSign]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (hAuxiliaryTagCardBound M0 le_rfl) 3
    have h3 := hgp (3 * cChain) (3 * cChain + 3) (by omega)
    have h4 := hgp 3 (3 * cChain + 3) (by omega)
    have h5 : g ^ (3 * cChain + 4) = g ^ (3 * cChain + 3) * g := pow_succ _ _
    have hTerminalRelation := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * cChain + 3))
    linarith
  have hPoweredScalePowTwentyLeBase : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (hAuxiliaryTagCardBound k (by omega)) 20
  have hPoweredScaleGeOne : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ hSummationOrLowerBound)
  have hDegreeConstantLeCostBase : fieldConstant ≤ g := (le_self_pow₀ data_const_le_T (by norm_num : (10:ℕ) ≠ 0)).trans (hAnalyticConstantLeT.trans hScaleLeCostBase)
  set hSingleTableBox := 100 * windowUpperNNReal * (T ^ k) ^ 20 with hX1
  have hCombinedLogArgumentGeOne : 1 ≤ hSingleTableBox := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) hPoweredScaleGeOne
  have hFirstWitness : Real.log hSingleTableBox ≤ g ^ (3 * cChain + 25) := by
    calc Real.log hSingleTableBox ≤ hSingleTableBox := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * cChain + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * cChain + 25) := by ring
  have hBasisScalePowerBound : 0 ≤ Real.log hSingleTableBox := Real.log_nonneg hCombinedLogArgumentGeOne
  have hGrowthOrNonneg : 0 ≤ 100 * fieldConstant * windowUpperNNReal * Real.log hSingleTableBox := by positivity
  have hC : 100 * fieldConstant * windowUpperNNReal * Real.log hSingleTableBox ≤ g ^ (6 * cChain + 31) := by
    calc 100 * fieldConstant * windowUpperNNReal * Real.log hSingleTableBox ≤ g * g * g ^ (3 * cChain + 4) * g ^ (3 * cChain + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * cChain + 31) := by ring
  have hC' : 100 * fieldConstant * windowUpperNNReal * Real.log hSingleTableBox ≤ g ^ (21 * cChain + 131) := hC.trans (hgp _ _ (by omega))
  have hInitialDegreeBudgetLe : IndicatorTermIndex ≤ g * G' + g ^ (3 * cChain) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact hAuxiliaryTagCardBound _ (by rw [hNormNonzeroOrSign]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right hGoodCardSplit hInitialCapacityNonneg, mul_le_mul_of_nonneg_left h1 hStrictNondegeneracy]
  set Z := β * G' with integerNodeProjectiveConv
  set w := g ^ (6 * cChain + 31) with hw
  have hw1 : 1 ≤ w := hCostBasePowersGeOne _
  have hFirstComparisonBound : g ≤ w := by simpa using hgp 1 (6 * cChain + 31) (by omega)
  have hExtendedBudgetLeLogArgument : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right hOneLeScale hInitialCapacityNonneg; rw [one_mul] at this; rw [integerNodeProjectiveConv]; exact this
  have hBetaLeLogArgument : β ≤ Z := by rw [integerNodeProjectiveConv]; exact le_mul_of_one_le_right hStrictNondegeneracy hInitialCapacityGeOne
  set I := 2 * IndicatorTermIndex + 2 * B₁ + 100 * fieldConstant * windowUpperNNReal * Real.log hSingleTableBox + B₂ + 3 with hI
  have hJointTailEstimate : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul hFirstComparisonBound hExtendedBudgetLeLogArgument hInitialCapacityNonneg (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul hBetaLeLogArgument hFirstComparisonBound hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have hFirstDerivedBound : g ^ (3 * cChain) ≤ w := hgp _ _ (by omega)
    have hSecondDerivedBound : g ^ 3 ≤ w := hgp _ _ (by omega)
    have hOutputRelation : w ≤ w * Z := le_mul_of_one_le_right (by linarith) hFirstLowerBound
    have hBasisOrProductIdentity : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 hFirstLowerBound
    rw [hI]; linarith
  set Y := 100 * fieldConstant * (22 * windowUpperNNReal + 56) * I * (T ^ k) ^ 20 with hY
  have hLocalComponentIdentity : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * fieldConstant := by linarith
    have a2 : 1 ≤ 22 * windowUpperNNReal + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) hPoweredScaleGeOne
  have hAdjustedScaleComparison : Y ≤ g ^ (9 * cChain + 59) * Z := by
    have a1 : 100 * fieldConstant ≤ g * g := mul_le_mul hCostBaseGeHundred hDegreeConstantLeCostBase hUniformConstantNonneg hg0
    have a2 : 22 * windowUpperNNReal + 56 ≤ 78 * g ^ (3 * cChain + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * cChain + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * cChain + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * cChain + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul hCostBaseGeHundred hCostBaseGeHundred (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * cChain + 59) * Z := by rw [hw]; ring
  have hLogYUpper : Real.log Y ≤ g ^ (9 * cChain + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have hLogCostBaseNonneg : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * cChain + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * cChain + 59) * Z) := Real.log_le_log (by linarith) hAdjustedScaleComparison
      _ = ((9 * cChain + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * cChain + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * cChain + 61) := by
          have e1 : g ^ (9 * cChain + 61) = g ^ (9 * cChain + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * cChain + 59) * g := le_mul_of_one_le_left hg0 (hCostBasePowersGeOne _)
          have hSecondComponentWitness := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * cChain + 59) * g)
          linarith
  have hLogYNonneg : 0 ≤ Real.log Y := Real.log_nonneg hLocalComponentIdentity
  have hD : 100 * fieldConstant ^ 3 * (22 * windowUpperNNReal + 56) * Real.log Y ^ 2 ≤ g ^ (21 * cChain + 131) := by
    have a1 : fieldConstant ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ hUniformConstantNonneg hDegreeConstantLeCostBase 3
    have a2 : 22 * windowUpperNNReal + 56 ≤ 78 * g ^ (3 * cChain + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * cChain + 61)) ^ 2 := pow_le_pow_left₀ hLogYNonneg hLogYUpper 2
    calc 100 * fieldConstant ^ 3 * (22 * windowUpperNNReal + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * cChain + 4)) * (g ^ (9 * cChain + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * cChain + 130) := by ring
      _ ≤ g * g ^ (21 * cChain + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * cChain + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (cChain + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have hExponentProductGeOne : 1 ≤ M0 := by omega
  have hPointwiseFormula : (M0 + 1) * (21 * cChain + 132) ≤ c := by
    have e : 1000 * (cChain + 2) * (k + 2) * (c₁ + 2) = 1000 * (cChain + 2) * M0 := by rw [hNormNonzeroOrSign]; ring
    rw [e] at hc
    exact exponent_cost_le_of_product_bound hExponentProductGeOne hc
  have hfin : g ^ (21 * cChain + 132) ≤ β := by
    have h : (g ^ (21 * cChain + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * cChain + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * cChain + 132)) * (R ^ c) ^ (21 * cChain + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * cChain + 132)) * β ^ (21 * cChain + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * cChain + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ hOneLeScale hPointwiseFormula
    exact (pow_le_pow_iff_left₀ (by positivity) hStrictNondegeneracy hc0).1 h
  have h4 : 4 * g ^ (21 * cChain + 131) ≤ g ^ (21 * cChain + 132) := by
    have e : g ^ (21 * cChain + 132) = g ^ (21 * cChain + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * cChain + 131))
    linarith
  have hReplicationBetaComparison : β ≤ N * β := le_mul_of_one_le_left hStrictNondegeneracy hN1
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.LargePrimeCostBounds
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.WeightedGridErrorBounds

/-- Grid and approximation errors multiplied by a local point radius bound fit within a weighted prime budget with an inverse cubic scale term. -/
theorem weighted_grid_error_le_prime_budget {ι : Type} (S : Finset ι) (wt hScaledPrimeConv : ι → ℝ) {T β N z ε fieldConstant rowPolynomialPreimage E₀ hFinitePointOrScalarParameter : ℝ} {k : ℕ}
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
  have hFieldConstantSqLeT : fieldConstant ^ 2 ≤ T := (pow_le_pow_right₀ data_const_le_T (by norm_num : 2 ≤ 10)).trans hAnalyticConstantLeT
  have hDegreeConstantLeBaseScale : fieldConstant ≤ T := by
    have : fieldConstant ≤ fieldConstant ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ hFinitePointOrScalarParameter * N := by nlinarith
  have hMagnitudeNonneg : 0 ≤ hFinitePointOrScalarParameter * N := by linarith
  have hFirstConstraint : 1 ≤ Real.sqrt (hFinitePointOrScalarParameter * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have hSecondConstraint : Real.sqrt (hFinitePointOrScalarParameter * N) ^ 2 = hFinitePointOrScalarParameter * N := Real.sq_sqrt hMagnitudeNonneg
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have hScaleComparisonBound : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq hTargetNonzero.le
  have hsq : Real.sqrt (hFinitePointOrScalarParameter * N * z) = Real.sqrt (hFinitePointOrScalarParameter * N) * Real.sqrt z := Real.sqrt_mul hMagnitudeNonneg z
  rw [hsq] at hProximityUpperBound
  rw [one_div]
  have hTPowKPos : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ hSummationOrLowerBound hk
  have hPoweredScaleGeOne : 1 ≤ T ^ k := one_le_pow₀ hSummationOrLowerBound
  have hNormalizationFactorCondition : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) hTPowKPos 5
  have hFifthPowerLeTwentieth : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ hPoweredScaleGeOne (by norm_num)
  have hScaledBetaLtFloorSucc : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) hNormalizationFactorCondition
  have hInvTwentiethLeInvFifth : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) hFifthPowerLeTwentieth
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
    have hTerminalRelation : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right hLogFourLowerBound hTerminalRelation
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F ≤ 430 * T * u := by
    have e1 : fieldConstant * δ ≤ T * u := mul_le_mul hDegreeConstantLeBaseScale (hInvTwentiethLeInvFifth.trans hScaledBetaLtFloorSucc) total_error_nonneg hTargetNonzero.le
    have e2 : fieldConstant ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right hFieldConstantSqLeT hu0.le
    have hFirstDerivedBound : fieldConstant * F ≤ T * u := mul_le_mul hDegreeConstantLeBaseScale hScaledBetaLtFloorSucc hF0 hTargetNonzero.le
    linarith
  have hQuantityNonneg : 0 ≤ 340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F := by
    have := mul_nonneg hUniformConstantNonneg total_error_nonneg
    have := mul_nonneg (sq_nonneg fieldConstant) hu0.le
    have := mul_nonneg hUniformConstantNonneg hF0
    linarith
  have hCombinedChannelBound : (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * T ^ 5 ≤ 1 := by
    calc (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have hScaledGridErrorLeInvCube : (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * T ^ 2 * T ^ 3
        = (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * T ^ 5 := by ring
      _ ≤ 1 := hCombinedChannelBound
  have hRadiusLeX : 30 * δ + 80 * fieldConstant ^ 2 * u * a + 310 * fieldConstant * δ + 10 * fieldConstant * E₀ ≤
      (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * a := by
    have r1 := mul_nonneg total_error_nonneg (sub_nonneg.2 data_const_le_T)
    have r2 := mul_nonneg (mul_nonneg hUniformConstantNonneg total_error_nonneg) (sub_nonneg.2 hFirstConstraint)
    have hComparisonAfterNonnegMul : fieldConstant * E₀ ≤ fieldConstant * (F * a) := mul_le_mul_of_nonneg_left hAuxiliaryUniform hUniformConstantNonneg
    nlinarith
  have hPointwiseTermControl : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ hScaledPrimeConv p → m ≤ β * T →
      (30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 hComparisonInequality
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * fieldConstant ^ 2 * ε * (hFinitePointOrScalarParameter * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) hMagnitudeNonneg) hs0
    have hLeadingCoordinatesZero : 80 * fieldConstant ^ 2 * ε * a * (m * (a * s)) ≤ N * hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s) := by
      calc 80 * fieldConstant ^ 2 * ε * a * (m * (a * s)) = (80 * fieldConstant ^ 2 * ε * (hFinitePointOrScalarParameter * N) * s) * m := by
            rw [← hSecondConstraint]; ring
        _ ≤ (80 * fieldConstant ^ 2 * ε * (hFinitePointOrScalarParameter * N) * s) * hScaledPrimeConv p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s) := by ring
    have hBetaMulScaleGeOne : 0 ≤ β * T := mul_nonneg hβ hTargetNonzero.le
    have hRemainingCoordinateBounds : (30 * δ + 80 * fieldConstant ^ 2 * u * a + 310 * fieldConstant * δ + 10 * fieldConstant * E₀) * (m * (a * s)) ≤
        N * hFinitePointOrScalarParameter * (β / T ^ 3) := by
      calc (30 * δ + 80 * fieldConstant ^ 2 * u * a + 310 * fieldConstant * δ + 10 * fieldConstant * E₀) * (m * (a * s))
          ≤ ((340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right hRadiusLeX hmas
        _ = (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * (hFinitePointOrScalarParameter * N) * (m * s) := by
            rw [← hSecondConstraint]; ring
        _ ≤ (340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * (hFinitePointOrScalarParameter * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hComparisonInequality hScaleComparisonBound hs0 hBetaMulScaleGeOne) (mul_nonneg hQuantityNonneg hMagnitudeNonneg)
        _ = (hFinitePointOrScalarParameter * N * β) * ((340 * fieldConstant * δ + 80 * fieldConstant ^ 2 * u + 10 * fieldConstant * F) * T ^ 2) := by ring
        _ ≤ (hFinitePointOrScalarParameter * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left hScaledGridErrorLeInvCube (mul_nonneg hMagnitudeNonneg hβ)
        _ = N * hFinitePointOrScalarParameter * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * fieldConstant ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * fieldConstant ^ 2 * u * a + 310 * fieldConstant * δ + 10 * fieldConstant * E₀) * (m * (a * s)) := by ring
      _ ≤ N * hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s) + N * hFinitePointOrScalarParameter * (β / T ^ 3) := add_le_add hLeadingCoordinatesZero hRemainingCoordinateBounds
      _ = N * (hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s + β / T ^ 3)) := by ring
  have hGrowthOrNonneg : 0 ≤ 30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg hUniformConstantNonneg (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hUniformConstantNonneg) h2
    linarith
  calc 30 * δ * rowPolynomialPreimage + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ) * rowPolynomialPreimage
      = (30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ)) * rowPolynomialPreimage := by ring
    _ ≤ (30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (hScaledPrimeConv p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left hProximityUpperBound hGrowthOrNonneg
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * fieldConstant * (2 * (4 * fieldConstant * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (hScaledPrimeConv p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact hPointwiseTermControl p hp _ (le_min (hMappedStepMeasurable p hp) (mul_nonneg hβ hTargetNonzero.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (hFinitePointOrScalarParameter * (80 * fieldConstant ^ 2 * ε * hScaledPrimeConv p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.WeightedGridErrorBounds
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

/-- Constructs a mesh and two grid indices with exponential values near the reference prime and at a controlled larger scale. -/
theorem exists_scaled_exp_window_near_prime (c c' : ℕ) {u T : ℝ} (hu : 200 ≤ u) (hT : 50 * u ^ (c' + 1) ≤ T) {q₀ : ℕ}
    (hq : u ^ (c + c' + 4) ≤ q₀) :
    ∃ (η : ℝ) (Lp K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧ T⁻¹ ≤ η ∧
      q₀ * (1 - 6 / u) ≤ Real.exp (Lp * η) ∧ Real.exp (Lp * η) ≤ q₀ * (1 - 4 / u) ∧
      Real.exp (Lp * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ Lp * η + 7 / u ∧
      u ^ c' ≤ Real.exp (Lp * η) ∧ 2 ≤ Real.exp (Lp * η) ∧ K ≤ 2 * Lp ∧
      4 * u ^ (c + 2) * Real.exp (Lp * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ 8 * u ^ (c + 2) * q₀ ∧ (K : ℝ) ≤ 100 * u ^ (c' + 1) * Real.log q₀ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hParameterPowersGeOne : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have hLowerPos : ∀ n : ℕ, 0 < u ^ n := fun n => pow_pos hu0 n
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have hInvParameterLeOneTwoHundredth : u⁻¹ ≤ 1 / 200 := by
    rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu
  have hFourDivEqMulInv : 4 / u = 4 * u⁻¹ := by ring
  have hSixDivEqMulInv : 6 / u = 6 * u⁻¹ := by ring
  have hSevenDivEqMulInv : 7 / u = 7 * u⁻¹ := by ring
  set P : ℝ := u ^ (c' + 1) with hP
  have hP0 : 0 < P := hLowerPos (c' + 1)
  set η : ℝ := (50 * P)⁻¹ with hη
  have hP1 : u ^ c' ≤ P := pow_le_pow_right₀ hu1 (Nat.le_succ c')
  have hP2 : u ≤ P := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ P := pow_le_pow_right₀ hu1 (by omega)
  have hEtaPos : 0 < η := inv_pos.2 (by linarith)
  have hMeshLeOneFiftieth : η ≤ 1 / 50 := by
    rw [hη, show (1 : ℝ) / 50 = (50 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [hParameterPowersGeOne (c' + 1)])
  have hMeshLeInvParameterPow : η ≤ (u ^ c')⁻¹ := by
    rw [hη]; exact inv_anti₀ (hLowerPos c') (by linarith)
  have hMeshLeInvParameter : η ≤ u⁻¹ := by
    rw [hη]; exact inv_anti₀ hu0 (by linarith)
  have hInvScaleLeMesh : T⁻¹ ≤ η := by
    rw [hη]; exact inv_anti₀ (by linarith) hT
  have hInvMeshEqFiftyMulPower : η⁻¹ = 50 * P := by rw [hη, inv_inv]
  have hGrowthPowerLeReferencePrime : u ^ (c + 3) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have hMeshPowerLeReferencePrime : u ^ (c' + 1) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have hScalarSignOrAnnihilation : (0 : ℝ) < q₀ := lt_of_lt_of_le (hLowerPos _) hq
  set s : ℝ := 1 - 4 / u with hs
  have hs1 : s ≤ 1 := by rw [hs, hFourDivEqMulInv]; linarith
  have hComplexSumBound : 1 / 2 ≤ s := by rw [hs, hFourDivEqMulInv]; linarith
  have hs0 : 0 < s := by linarith
  have hScaledPrimeUpperPos : 0 < (q₀ : ℝ) * s := mul_pos hScalarSignOrAnnihilation hs0
  have hHalfPrimeLeScaledUpper : (q₀ : ℝ) / 2 ≤ q₀ * s := by
    have := mul_le_mul_of_nonneg_left hComplexSumBound hScalarSignOrAnnihilation.le
    linarith
  set v : ℝ := Real.log (q₀ * s) with statusFlagWeight
  have hComponentIdentity : 0 ≤ v := Real.log_nonneg (by linarith [hParameterPowersGeOne (c' + 1)])
  have hExpUpperEndpointEq : Real.exp v = q₀ * s := Real.exp_log hScaledPrimeUpperPos
  have hLogUpperEndpointLeLogPrime : v ≤ Real.log q₀ := by
    rw [statusFlagWeight, Real.log_mul hScalarSignOrAnnihilation.ne' hs0.ne']; linarith [Real.log_nonpos hs0.le hs1]
  set Lp : ℕ := ⌊v / η⌋₊ with hL
  have hZeroTermFiniteOrScalePos : (Lp : ℝ) ≤ v / η := Nat.floor_le (div_nonneg hComponentIdentity hEtaPos.le)
  have hFirstWitness : (Lp : ℝ) * η ≤ v := (le_div_iff₀ hEtaPos).1 hZeroTermFiniteOrScalePos
  have hL2 : v < ((Lp : ℝ) + 1) * η := (div_lt_iff₀ hEtaPos).1 (Nat.lt_floor_add_one _)
  have hLowerCountGeScalePower : v < (Lp : ℝ) * η + η := by rw [add_mul, one_mul] at hL2; exact hL2
  have hUniformUpperOrConvexity : Real.exp (Lp * η) ≤ q₀ * s := by rw [← hExpUpperEndpointEq]; exact Real.exp_le_exp.2 hFirstWitness
  have hUniformPointwiseBound : (q₀ : ℝ) * (1 - 6 / u) ≤ Real.exp (Lp * η) := by
    have h1 : Real.exp (v + -η) ≤ Real.exp (Lp * η) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 - η ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
    rw [Real.exp_add, hExpUpperEndpointEq] at h1
    have hs' : s = 1 - 4 * u⁻¹ := by rw [hs, hFourDivEqMulInv]
    have h3 : 1 - 6 / u ≤ s * (1 - η) := by
      rw [mul_sub, mul_one, hSixDivEqMulInv]; linarith [mul_le_of_le_one_left hEtaPos.le hs1]
    have h4 : (q₀ : ℝ) * (s * (1 - η)) ≤ q₀ * s * Real.exp (-η) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hScaledPrimeUpperPos.le
    calc (q₀ : ℝ) * (1 - 6 / u) ≤ q₀ * (s * (1 - η)) := mul_le_mul_of_nonneg_left h3 hScalarSignOrAnnihilation.le
      _ ≤ _ := h4
      _ ≤ _ := h1
  have hMidpointCalculation : (q₀ : ℝ) / 2 ≤ Real.exp (Lp * η) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - 6 / u := by rw [hSixDivEqMulInv]; linarith
    have := mul_le_mul_of_nonneg_left h1 hScalarSignOrAnnihilation.le
    linarith
  set w : ℝ := Real.log (4 * u ^ (c + 2)) with hw
  have hGrowthFactorGeOne : 1 ≤ 4 * u ^ (c + 2) := by linarith [hParameterPowersGeOne (c + 2)]
  have hw0 : 0 ≤ w := Real.log_nonneg hGrowthFactorGeOne
  have hExpGrowthLogEq : Real.exp w = 4 * u ^ (c + 2) := Real.exp_log (by linarith)
  set J : ℕ := ⌈w / η⌉₊ with shift_scale_tendsto_atTop
  have hJ1 : w ≤ (J : ℝ) * η := (div_le_iff₀ hEtaPos).1 (Nat.le_ceil _)
  have hJ2 : (J : ℝ) * η < w + η := by
    have := Nat.ceil_lt_add_one (div_nonneg hw0 hEtaPos.le)
    rw [← shift_scale_tendsto_atTop] at this
    have h := mul_lt_mul_of_pos_right this hEtaPos
    rw [add_mul, div_mul_cancel₀ _ hEtaPos.ne', one_mul] at h
    exact h
  set K : ℕ := Lp + J with hK
  have hGridSpacingBound : (K : ℝ) * η = Lp * η + J * η := by rw [hK]; push_cast; ring
  have hwv : w + 2 * η ≤ v := by
    have hLowerEstimate : 2 * η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hPositiveMargin : 4 * u ^ (c + 2) * 2 ≤ q₀ * s := by
      have h4 : u ^ (c + 3) = u ^ (c + 2) * u := pow_succ u (c + 2)
      have h5 := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ u by linarith) (hLowerPos (c + 2)).le
      linarith
    have hLogScaleEstimate : Real.log (4 * u ^ (c + 2) * 2) ≤ v :=
      Real.log_le_log (by linarith [hLowerPos (c + 2)]) hPositiveMargin
    rw [Real.log_mul (by linarith [hLowerPos (c + 2)] : (0 : ℝ) < 4 * u ^ (c + 2)).ne' (by norm_num)] at hLogScaleEstimate
    rw [hw]; linarith
  have hInitialIndexLeNearPrimeIndex : J ≤ Lp := by
    have h1 : (J : ℝ) * η < (Lp : ℝ) * η := by linarith
    have h2 : (J : ℝ) < Lp := lt_of_mul_lt_mul_right h1 hEtaPos.le
    exact_mod_cast h2.le
  refine ⟨η, Lp, K, hEtaPos, hMeshLeOneFiftieth, hMeshLeInvParameterPow, hMeshLeInvParameter, hInvScaleLeMesh, hUniformPointwiseBound, hUniformUpperOrConvexity, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  ·
    have : s ≤ 1 - 1 / T := by rw [hs, hFourDivEqMulInv, one_div]; linarith
    exact le_trans hUniformUpperOrConvexity (mul_le_mul_of_nonneg_left this hScalarSignOrAnnihilation.le)
  ·
    set r : ℝ := 1 - 6 / u with hr
    have hr0 : 0 < r := by rw [hr, hSixDivEqMulInv]; linarith
    have hlr : Real.log (q₀ * r) ≤ Lp * η := by
      have := Real.log_le_log (mul_pos hScalarSignOrAnnihilation hr0) hUniformPointwiseBound
      rwa [Real.log_exp] at this
    rw [Real.log_mul hScalarSignOrAnnihilation.ne' hr0.ne'] at hlr
    have hinv : r⁻¹ ≤ 1 + 7 * u⁻¹ := by
      have hmul : 1 ≤ r * (1 + 7 * u⁻¹) := by
        have e : (1 - 6 * u⁻¹) * (1 + 7 * u⁻¹) = 1 + u⁻¹ - 42 * (u⁻¹ * u⁻¹) := by ring
        have := mul_le_mul_of_nonneg_left hInvParameterLeOneTwoHundredth hui.le
        rw [hr, hSixDivEqMulInv, e]; linarith
      calc r⁻¹ ≤ r⁻¹ * (r * (1 + 7 * u⁻¹)) := le_mul_of_one_le_right (inv_nonneg.2 hr0.le) hmul
        _ = 1 + 7 * u⁻¹ := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hr0
    rw [hSevenDivEqMulInv]; linarith
  ·
    have h4 : u ^ (c' + 1) = u ^ c' * u := pow_succ u c'
    have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u by linarith) (hLowerPos c').le
    linarith
  · linarith
  · have h1 : Real.exp (Lp * η + w) ≤ Real.exp (K * η) := Real.exp_le_exp.2 (by rw [hGridSpacingBound]; linarith)
    rw [Real.exp_add, hExpGrowthLogEq] at h1
    linarith
  · have h1 : Real.exp (K * η) ≤ Real.exp (v + w + η) := Real.exp_le_exp.2 (by rw [hGridSpacingBound]; linarith)
    rw [Real.exp_add, Real.exp_add, hExpUpperEndpointEq, hExpGrowthLogEq] at h1
    have he : Real.exp η ≤ 2 := by
      have h2 : η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
        _ = 2 := Real.exp_log (by norm_num)
    have hScaledPrimeUpperLePrime : (q₀ : ℝ) * s ≤ q₀ := mul_le_of_le_one_right hScalarSignOrAnnihilation.le hs1
    calc Real.exp (K * η) ≤ q₀ * s * (4 * u ^ (c + 2)) * Real.exp η := h1
      _ ≤ q₀ * (4 * u ^ (c + 2)) * 2 := by gcongr
      _ = 8 * u ^ (c + 2) * q₀ := by ring
  ·
    have hK2 : (K : ℝ) ≤ 2 * Lp := by exact_mod_cast (show K ≤ 2 * Lp by omega)
    have hWitnessComparison : (Lp : ℝ) ≤ 50 * P * v := by rw [div_eq_mul_inv, hInvMeshEqFiftyMulPower] at hZeroTermFiniteOrScalePos; linarith
    have := mul_le_mul_of_nonneg_left hLogUpperEndpointLeLogPrime (by linarith : (0 : ℝ) ≤ 100 * P)
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FiniteSubproductSelection

/-- From a finite product of nonnegative factors bounded by a common factor, a subproduct reaches a target with at most that multiplicative overshoot. -/
theorem exists_subset_prod_between {α : Type*} [DecidableEq α] (f : α → ℝ) (B X : ℝ) (hB : 1 ≤ B)
    (hX : 1 ≤ X) (s : Finset α) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ B) (h : X ≤ ∏ a ∈ s, f a) :
    ∃ t ⊆ s, X ≤ ∏ a ∈ t, f a ∧ ∏ a ∈ t, f a ≤ B * X := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, h, ?_⟩
    simp only [Finset.prod_empty] at h ⊢
    nlinarith
  | insert a s ha ih =>
    have hf' : ∀ b ∈ s, 0 ≤ f b ∧ f b ≤ B := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    by_cases hs : X ≤ ∏ b ∈ s, f b
    · obtain ⟨t, scalarExtensionGaloisAction, h1, h2⟩ := ih hf' hs
      exact ⟨t, scalarExtensionGaloisAction.trans (Finset.subset_insert a s), h1, h2⟩
    · push_neg at hs
      refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      have hp : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => (hf' b hb).1
      nlinarith [ha0.1, ha0.2]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FiniteSubproductSelection

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis.Field

/-- A sufficiently large quadrupling window contains discriminant coprime primes whose product reaches a prescribed target with a controlled multiplicative overshoot. -/
theorem exists_coprime_prime_prod_quad_window (L : Type) [Field L] [NumberField L] :
    ∃ Z₀ : ℝ, ∀ Z X : ℝ, Z₀ ≤ Z → 1 ≤ X → Real.log X ≤ Z →
      ∃ Qs : Finset Nat.Primes, (∀ Q ∈ Qs, IsDiscriminantCoprimePrime L Q ∧ Z < (Q : ℝ) ∧ (Q : ℝ) ≤ 4 * Z) ∧
        X ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ∧ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ 4 * Z * X := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ShuktaAnalysis.eventually_le_theta_quad_sub_theta
  refine ⟨max a (max ((NumberField.discr L).natAbs : ℝ) 1), ?_⟩
  intro Z X integerNodeProjectiveConv hX log_node_abs_le_sq
  have hSlopeAnalytic : a ≤ Z := le_of_max_le_left integerNodeProjectiveConv
  have hSlopeRegularity : ((NumberField.discr L).natAbs : ℝ) ≤ Z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans integerNodeProjectiveConv)
  have hFirstLowerBound : 1 ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans integerNodeProjectiveConv)
  have hFirstInputUniform : 0 ≤ Z := by linarith
  set s : Finset Nat.Primes := (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime with hQuotientOrIndexSetDef
  have hmem : ∀ Q ∈ s, Z < ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ 4 * Z := by
    intro Q hQ
    have hQ' := Finset.mem_Ioc.1 (Finset.mem_subtype.1 (hQuotientOrIndexSetDef ▸ hQ :
      Q ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime))
    exact ⟨(Nat.floor_lt hFirstInputUniform).1 hQ'.1, (Nat.le_floor_iff (by linarith)).1 hQ'.2⟩
  have hTermBitBound : ∀ Q ∈ s, IsDiscriminantCoprimePrime L Q := by
    intro Q hQ
    unfold IsDiscriminantCoprimePrime
    intro hdvd
    have hSideCondition : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (Q : ℕ) ∣ (NumberField.discr L).natAbs := Int.ofNat_dvd_left.1 hdvd
    have h2 : (Q : ℕ) ≤ (NumberField.discr L).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hSideCondition) h1
    have h3 : ((Q : ℕ) : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by exact_mod_cast h2
    linarith [(hmem Q hQ).1]
  have hPrimeProductCastEq : ∏ Q ∈ s, ((Q : ℕ) : ℝ) =
      ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := by
    rw [hQuotientOrIndexSetDef]
    exact Finset.prod_subtype_eq_prod_filter _
  have hQuantityNonneg : 0 < X := by linarith
  have hStrictThresholdCondition : X ≤ ∏ Q ∈ s, ((Q : ℕ) : ℝ) := by
    rw [hPrimeProductCastEq]
    have hpos : ∀ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (0 : ℝ) < p := fun p hp => by
      exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hP : 0 < ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := Finset.prod_pos hpos
    rw [← Real.log_le_log_iff hQuantityNonneg hP, Real.log_prod (fun p hp => (hpos p hp).ne'),
      sum_log_primes_quad_window_eq_theta Z hFirstInputUniform]
    linarith [ha Z hSlopeAnalytic]
  obtain ⟨t, scalarExtensionGaloisAction, h1, h2⟩ := FiniteSubproductSelection.exists_subset_prod_between (fun Q : Nat.Primes => ((Q : ℕ) : ℝ))
    (4 * Z) X (by linarith) hX s (fun Q hQ => ⟨by positivity, (hmem Q hQ).2⟩) hStrictThresholdCondition
  refine ⟨t, fun Q hQ => ⟨hTermBitBound Q (scalarExtensionGaloisAction hQ), hmem Q (scalarExtensionGaloisAction hQ)⟩, ?_, ?_⟩
  · push_cast
    exact h1
  · push_cast
    exact h2

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DyadicRounding

/-- A monotone sequence bounded below by one admits monotone dyadic upper approximations within a factor of four. -/
theorem exists_monotone_pow_two_approx (X : ℕ → ℝ) (hX : ∀ n, 1 ≤ X n) (hmono : Monotone X) :
    ∃ e : ℕ → ℕ, Monotone e ∧ ∀ n, X n ≤ 2 ^ e n ∧ (2 : ℝ) ^ e n ≤ 4 * X n := by
  refine ⟨fun n => Nat.clog 2 ⌈X n⌉₊, fun i j h => Nat.clog_mono_right 2 (Nat.ceil_mono (hmono h)),
    fun n => ⟨?_, ?_⟩⟩
  · calc X n ≤ (⌈X n⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((2 ^ Nat.clog 2 ⌈X n⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
      _ = 2 ^ Nat.clog 2 ⌈X n⌉₊ := by push_cast; ring
  · have h0 := hX n
    have hc : (⌈X n⌉₊ : ℝ) < X n + 1 := Nat.ceil_lt_add_one (by linarith)
    rcases Nat.lt_or_ge 1 ⌈X n⌉₊ with h1 | h1
    · have h2 : 2 ^ (Nat.clog 2 ⌈X n⌉₊ - 1) < ⌈X n⌉₊ := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have hpos : 0 < Nat.clog 2 ⌈X n⌉₊ := Nat.clog_pos (by norm_num) h1
      have h3 : 2 ^ Nat.clog 2 ⌈X n⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈X n⌉₊ - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h5 : ((2 ^ (Nat.clog 2 ⌈X n⌉₊ - 1) : ℕ) : ℝ) < ⌈X n⌉₊ := by exact_mod_cast h2
      have h4 : ((2 ^ Nat.clog 2 ⌈X n⌉₊ : ℕ) : ℝ) < 2 * (⌈X n⌉₊ : ℝ) := by
        rw [h3]; push_cast at h5 ⊢; linarith
      push_cast at h4
      linarith
    · have : Nat.clog 2 ⌈X n⌉₊ = 0 := Nat.clog_of_right_le_one h1 2
      show (2 : ℝ) ^ Nat.clog 2 ⌈X n⌉₊ ≤ 4 * X n
      rw [this]; norm_num; linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DyadicRounding
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationParameterBounds

theorem neg_div_pow_le_inv_pow_of_mul_le {T : ℝ} (hSummationOrLowerBound : 1 ≤ T) {windowWidthExponent fieldDegreeNat windowLowerExponent : ℕ} (hd : 1 ≤ fieldDegreeNat) (h : windowWidthExponent * (3 * fieldDegreeNat) ≤ windowLowerExponent) :
    T ^ (-((windowLowerExponent : ℝ) / (3 * (fieldDegreeNat : ℝ)))) ≤ (T ^ windowWidthExponent)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hSummationOrLowerBound
  have hFieldDegreeCastGeOne : (1 : ℝ) ≤ fieldDegreeNat := by exact_mod_cast hd
  rw [neg_le_neg_iff, le_div_iff₀ (by linarith)]
  have h' : ((windowWidthExponent * (3 * fieldDegreeNat) : ℕ) : ℝ) ≤ (windowLowerExponent : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem target_mass_le_norm_sq_placed_add {T C Y Λ : ℝ} {a z A : ℕ} (hSummationOrLowerBound : 1 ≤ T) (hGrowthOrNonneg : 0 < C) (hExponentLeT : C ≤ T)
    (hA : a + z + 1 ≤ A) (hY : T ^ A ≤ Y) (hΛ : (T ^ z)⁻¹ * Y / C ≤ Λ) : T ^ a ≤ Λ := by
  have hTargetNonzero : 0 < T := by linarith
  have hb : 0 < T ^ z := pow_pos hTargetNonzero z
  have h1 : T ^ a * T ^ z * T ≤ Y := by
    rw [← pow_add, ← pow_succ]; exact (pow_le_pow_right₀ hSummationOrLowerBound hA).trans hY
  have h2 : T ^ a * T ≤ (T ^ z)⁻¹ * Y := by
    rw [le_inv_mul_iff₀ hb]
    calc T ^ z * (T ^ a * T) = T ^ a * T ^ z * T := by ring
      _ ≤ Y := h1
  have h3 : T ^ a * C ≤ T ^ a * T := mul_le_mul_of_nonneg_left hExponentLeT (pow_pos hTargetNonzero a).le
  have h4 : T ^ a ≤ (T ^ z)⁻¹ * Y / C := by rw [le_div_iff₀ hGrowthOrNonneg]; linarith
  exact h4.trans hΛ

/-- A single product lower bound provides bounds for scaled auxiliary powers, window products, and exponentials. -/
theorem product_budget_bounds_of_large_target {T Y N : ℝ} {W m : ℕ} (hSummationOrLowerBound : 1 ≤ T) (hY : 1 ≤ Y)
    (hN : (2 * Y * T ^ W) ^ (2 * m + 2) ≤ N) :
    (∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → (2 * Y) ^ (2 * m) * V ≤ N) ∧
    (∀ V : ℝ, 0 ≤ V → V ≤ T ^ W → 2 * Y * V ≤ N) ∧ ∀ x : ℝ, x ≤ m → Real.exp x ≤ N := by
  have hWindowScalePowerGeOne : 1 ≤ T ^ W := one_le_pow₀ hSummationOrLowerBound
  have hTwiceWindowStartGeOne : (1 : ℝ) ≤ 2 * Y := by linarith
  have hsplit : (2 * Y * T ^ W) ^ (2 * m + 2) = (2 * Y) ^ (2 * m + 2) * (T ^ W) ^ (2 * m + 2) :=
    mul_pow _ _ _
  have hStrictThresholdCondition : ∀ V : ℝ, 0 ≤ V → V ≤ (T ^ W) ^ (2 * m + 2) → (2 * Y) ^ (2 * m) * V ≤ N :=
    fun V hV0 hV => le_trans (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_right₀ hTwiceWindowStartGeOne (by omega)) hV hV0 (by positivity)) hN
  refine ⟨hStrictThresholdCondition, fun V hV0 hV => hStrictThresholdCondition V hV0 (hV.trans (le_self_pow₀ hWindowScalePowerGeOne (by omega))),
    fun V hV0 hV => ?_, fun x hx => ?_⟩
  · refine le_trans ?_ hN
    rw [hsplit]
    exact mul_le_mul (le_self_pow₀ hTwiceWindowStartGeOne (by omega)) (hV.trans (le_self_pow₀ hWindowScalePowerGeOne (by omega))) hV0
      (by positivity)
  · have h2 : (2 : ℝ) ≤ 2 * Y * T ^ W := by nlinarith
    refine le_trans ?_ hN
    calc Real.exp x ≤ Real.exp m := Real.exp_le_exp.2 hx
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) m
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

/-- The log of a product with a rounded dyadic factor is bounded by the prime logarithm contribution plus a scale dependent margin. -/
theorem log_dyadic_modulus_factor_le {m0 v q T r ℓ : ℝ} {k a : ℕ} (hm0 : 1 ≤ m0) (hComponentIdentity : 0 < v) (statusFlagWeight : v ≤ 2 * T ^ a)
    (hk : (2 : ℝ) ^ k ≤ 4 * (T ^ a * q ^ r)) (hq : 0 < q) (hTargetNonzero : 0 < T)
    (hPositiveMargin : Real.log (8 * m0) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    Real.log (m0 * 2 ^ k * v) ≤ r * Real.log q + (2 * a + 3) * ℓ := by
  have hrp : 0 < q ^ r := Real.rpow_pos_of_pos hq r
  have hpos : 0 < m0 * 2 ^ k * v := mul_pos (mul_pos (by linarith) (by positivity)) hComponentIdentity
  have hLowerBudgetEstimate : (8 * m0 : ℝ) ≠ 0 := (mul_pos (by norm_num) (by linarith)).ne'
  have hle : m0 * 2 ^ k * v ≤ 8 * m0 * T ^ (2 * a) * q ^ r := by
    calc m0 * 2 ^ k * v ≤ m0 * (4 * (T ^ a * q ^ r)) * (2 * T ^ a) := by
          have hBaseModulusSign : 0 ≤ m0 := by linarith
          gcongr
      _ = _ := by ring
  have hR : Real.log (8 * m0 * T ^ (2 * a) * q ^ r) =
      Real.log (8 * m0) + (2 * a) * Real.log T + r * Real.log q := by
    rw [Real.log_mul (mul_ne_zero hLowerBudgetEstimate (pow_pos hTargetNonzero _).ne') hrp.ne', Real.log_mul hLowerBudgetEstimate (pow_pos hTargetNonzero _).ne',
      Real.log_pow, Real.log_rpow hq]
    push_cast; ring
  have log_node_abs_le_sq := (Real.log_le_log hpos hle).trans_eq hR
  have hBasePos : 0 ≤ ℓ := (Real.log_nonneg (by linarith)).trans hPositiveMargin
  have hConstantLeThreshold : (2 * a : ℝ) * Real.log T ≤ (2 * a) * ℓ := mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

theorem log_enlarged_modulus_le_pow_twelve {N A Z X ℓ m : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (integerNodeProjectiveConv : 0 < Z) (hX : 1 ≤ X)
    (hNX : N ≤ 4 * Z * X) (hLogFourWindowLeEll : Real.log (4 * Z) ≤ ℓ) (hLogProductTargetLe : Real.log X ≤ (2 * m + 2) * ℓ)
    (hLogModulusFactorLe : Real.log A ≤ (2 * m + 1) * ℓ + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) (hm : 1 ≤ m) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  rw [Real.log_mul hN.ne' hA.ne']
  have h1 : Real.log N ≤ Real.log (4 * Z) + Real.log X := by
    rw [← Real.log_mul (mul_pos (by norm_num) integerNodeProjectiveConv).ne' (by linarith : (0 : ℝ) < X).ne']
    exact Real.log_le_log hN hNX
  have h5 : 4 * m + 2 * a + 7 ≤ m * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ m)
    have ha : (0 : ℝ) ≤ a := by positivity
    nlinarith
  have hTerminalRelation := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ ℓ)
  nlinarith

/-- The squared prime scaled quadratic window is at least the fourth power and satisfies the stated polynomial upper bound. -/
theorem prime_scaled_fourth_pow_bounds {m q : ℝ} {B : ℕ} (hm : 4 ≤ m) (hLowerEndpoint : 1 ≤ q) (hq : q ≤ m ^ (2 * B)) :
    m ^ 4 ≤ (q * m ^ 2) ^ 2 ∧ 4 * (q * m ^ 2) ^ 2 ≤ m ^ (4 * B + 5) := by
  have hm0 : 0 ≤ m := by linarith
  have hqm : 0 ≤ q * m ^ 2 := mul_nonneg (by linarith) (by positivity)
  constructor
  · have h1 : m ^ 2 ≤ q * m ^ 2 := le_mul_of_one_le_left (by positivity) hLowerEndpoint
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  · have h1 : q * m ^ 2 ≤ m ^ (2 * B + 2) := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 := pow_le_pow_left₀ hqm h1 2
    have h3 : (m ^ (2 * B + 2)) ^ 2 * m = m ^ (4 * B + 5) := by ring
    have h4 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (m ^ (2 * B + 2)) ^ 2)
    nlinarith

/-- The exponential grid endpoint and its index fit within a scale dominating the specified powers of the base parameter. -/
theorem exp_endpoint_and_index_le_scale {m T q E K : ℝ} {B c c' : ℕ} (hm : 200 ≤ m) (hScalarSignOrAnnihilation : 0 < q) (hq : q ≤ m ^ (2 * B))
    (hSummationOrLowerBound : m ^ (c + 2 * B + 3) ≤ T) (hTermwiseComparison : m ^ (c' + 2 * B + 2) ≤ T)
    (hE : E ≤ 8 * m ^ (c + 2) * q) (hK : K ≤ 100 * m ^ (c' + 1) * Real.log q) : E ≤ T ∧ K ≤ T := by
  have hm0 : 0 < m := by linarith
  constructor
  · have h1 : 8 * m ^ (c + 2) * q ≤ 8 * m ^ (c + 2) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ m) (pow_pos hm0 (c + 2 + 2 * B)).le
    have h3 : 8 * m ^ (c + 2) * m ^ (2 * B) = 8 * m ^ (c + 2 + 2 * B) := by ring
    have h4 : m * m ^ (c + 2 + 2 * B) = m ^ (c + 2 * B + 3) := by ring
    linarith
  · have hl : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hScalarSignOrAnnihilation]
    have h1 : 100 * m ^ (c' + 1) * Real.log q ≤ 100 * m ^ (c' + 1) * m ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (hl.trans hq) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : (100 : ℝ) ≤ m) (pow_pos hm0 (c' + 1 + 2 * B)).le
    have h3 : 100 * m ^ (c' + 1) * m ^ (2 * B) = 100 * m ^ (c' + 1 + 2 * B) := by ring
    have h4 : m * m ^ (c' + 1 + 2 * B) = m ^ (c' + 2 * B + 2) := by ring
    linarith

theorem four_mul_self_le_fourth_pow {m : ℝ} (hm : 4 ≤ m) : 4 * m * m ≤ m ^ 4 := by
  have h1 : (4 : ℝ) ≤ m * m := by nlinarith
  nlinarith

theorem mul_sq_le_cube_of_le {m ℓ : ℝ} (hBasePos : 0 ≤ ℓ) (hℓ : ℓ ≤ m) : m * ℓ ^ 2 ≤ m ^ 3 := by
  have := pow_le_pow_left₀ hBasePos hℓ 2
  nlinarith

theorem linear_log_budget_le_window {m ℓ x Z : ℝ} (hm : 4 ≤ m) (hℓ : ℓ ≤ m) (hx : x ≤ (2 * m + 2) * ℓ)
    (integerNodeProjectiveConv : m ^ 4 ≤ Z) : x ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hℓ (by linarith : (0 : ℝ) ≤ 2 * m + 2)
  have h2 : (2 * m + 2) * m ≤ 4 * m * m := by nlinarith
  linarith [four_mul_self_le_fourth_pow hm]

theorem two_mul_le_scaled_div {m β E T : ℝ} {B c : ℕ} (hm : 4 ≤ m) (hβ : 0 ≤ β) (hLeadingTermCondition : 0 ≤ E)
    (hE : E ≤ 2 * m ^ (2 * B)) (hT : m ^ (2 * B + c + 3) ≤ T) :
    2 * (m ^ 2 * (β * E * m ^ c)) ≤ β * T := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ 2 * (E * m ^ c) ≤ m ^ 2 * (2 * m ^ (2 * B) * m ^ c) := by gcongr
  have h2 : 2 * (m ^ 2 * (2 * m ^ (2 * B) * m ^ c)) = 4 * m ^ (2 * B + c + 2) := by ring
  have h3 := mul_le_mul_of_nonneg_right hm (pow_nonneg hm0 (2 * B + c + 2))
  have h4 : m * m ^ (2 * B + c + 2) = m ^ (2 * B + c + 3) := by ring
  have h5 : 2 * (m ^ 2 * (E * m ^ c)) ≤ T := by linarith
  calc 2 * (m ^ 2 * (β * E * m ^ c)) = β * (2 * (m ^ 2 * (E * m ^ c))) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left h5 hβ

/-- Constructs monotone dyadic exponents and positive moduli with the prescribed factorization and logarithmic bounds. -/
theorem exists_dyadic_modulus_schedule {T q ℓ d : ℝ} {a N₀ m₀ : ℕ} (hd : 1 ≤ d) (hSummationOrLowerBound : 1 ≤ T) (hLowerEndpoint : 1 ≤ q) (hm₀ : 1 ≤ m₀)
    (hN₀ : 0 < N₀) (hPositiveMargin : Real.log (8 * (m₀ : ℝ)) ≤ ℓ) (hT : Real.log T ≤ ℓ) :
    ∃ (e : ℕ → ℕ) (v₁ : ℕ) (componentModulus : ℕ → ℕ), v₁ = ⌈T ^ a⌉₊ ∧ (∀ n : ℕ, componentModulus n = m₀ * N₀ * 2 ^ e n * v₁) ∧
      (∀ n : ℕ, 0 < componentModulus n) ∧ (∀ n : ℕ, T ^ a * q ^ (((n : ℝ) + 1) / d) ≤ 2 ^ e n) ∧ Monotone e ∧
      (∀ n : ℕ, Real.log ((m₀ : ℝ) * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q / d + (2 * a + 3) * ℓ) ∧
      (∀ n : ℕ, (N₀ : ℝ) ≤ componentModulus n) ∧ ∀ n : ℕ, (componentModulus n : ℝ) = N₀ * ((m₀ : ℝ) * 2 ^ e n * v₁) := by
  have hTargetNonzero : 0 < T := by linarith
  have hScalarSignOrAnnihilation : 0 < q := by linarith
  obtain ⟨e, hDyadicExponentMonotone, he⟩ := DyadicRounding.exists_monotone_pow_two_approx (fun n => T ^ a * q ^ (((n : ℝ) + 1) / d))
    (fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSummationOrLowerBound) (Real.one_le_rpow hLowerEndpoint (by positivity)))
    (fun i j h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLowerEndpoint (by gcongr))
      (pow_pos hTargetNonzero a).le)
  have hv1 : 1 ≤ ⌈T ^ a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (pow_pos hTargetNonzero a)).ne'
  have hCeilScalePowLeTwice : (⌈T ^ a⌉₊ : ℝ) ≤ 2 * T ^ a := by
    have := Nat.ceil_lt_add_one (pow_pos hTargetNonzero a).le; linarith [one_le_pow₀ (n := a) hSummationOrLowerBound]
  have hBaseModulusCastGeOne : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hN : ∀ n, N₀ ≤ m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊ := fun n =>
    calc N₀ = 1 * N₀ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm₀ le_rfl) Nat.one_le_two_pow) hv1
  refine ⟨e, _, fun n => m₀ * N₀ * 2 ^ e n * ⌈T ^ a⌉₊, rfl, fun n => rfl,
    fun n => lt_of_lt_of_le hN₀ (hN n), fun n => (he n).1, hDyadicExponentMonotone, fun n => ?_,
    fun n => by exact_mod_cast hN n, fun n => by push_cast; ring⟩
  have h := log_dyadic_modulus_factor_le hBaseModulusCastGeOne (by exact_mod_cast hv1) hCeilScalePowLeTwice (he n).2 hScalarSignOrAnnihilation hTargetNonzero hPositiveMargin hT
  rw [div_mul_eq_mul_div] at h
  exact h

/-- A doubled window endpoint times a scale power is positive, dominates the doubled endpoint, and is bounded by a rounded power. -/
theorem twice_window_mul_pow_bounds {T Y windowGrowthExponent : ℝ} {W EncodedSlotCoordinate : ℕ} (hT : 2 ≤ T) (hLocalComponentIdentity : 1 ≤ Y) (hY : Y ≤ T ^ windowGrowthExponent)
    (hBt : windowGrowthExponent ≤ EncodedSlotCoordinate) : 0 < 2 * Y * T ^ W ∧ 2 * Y * T ^ W ≤ T ^ (EncodedSlotCoordinate + 1 + W) ∧ 2 * Y ≤ 2 * Y * T ^ W := by
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hRowScaleLower : 1 ≤ T ^ W := one_le_pow₀ hSummationOrLowerBound
  have hBaseMulPowNonneg : Y ≤ T ^ EncodedSlotCoordinate := by
    have h := Real.rpow_le_rpow_of_exponent_le hSummationOrLowerBound hBt
    rw [Real.rpow_natCast] at h
    exact hY.trans h
  refine ⟨mul_pos (by linarith) (by positivity), ?_, le_mul_of_one_le_right (by linarith) hRowScaleLower⟩
  calc 2 * Y * T ^ W ≤ T * T ^ EncodedSlotCoordinate * T ^ W := by gcongr
    _ = T ^ (EncodedSlotCoordinate + 1 + W) := by ring

theorem two_mul_param_le_scale_of_cube_le {m x T : ℝ} (hm : 2 ≤ m) (hx : x ≤ m) (hT : m ^ 3 ≤ T) : 2 * m * x ≤ T := by
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * m)
  have h2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ m * m)
  have h3 : m * m * m = m ^ 3 := by ring
  linarith

/-- The log of the auxiliary prime product times the modulus factor fits within the quadratic logarithmic budget. -/
theorem log_modulus_product_le_of_window {N A Z X ℓ m d lq M : ℝ} {a : ℕ} (hN : 0 < N) (hA : 0 < A) (integerNodeProjectiveConv : 0 < Z) (hX : 1 ≤ X)
    (hd : 1 ≤ d) (hNX : N ≤ 4 * Z * X) (hFourWindowLeLogScaleBase : 4 * Z ≤ M) (hM : Real.log M ≤ ℓ)
    (hLogProductTargetLe : Real.log X ≤ (2 * m + 2) * ℓ) (hLogModQNonneg : 0 ≤ lq) (hlq : lq ≤ ℓ) (hm : 1 ≤ m)
    (hLogModulusFactorLe : Real.log A ≤ (2 * m + 1) * lq / d + (2 * a + 3) * ℓ) (hℓ : (2 * a + 11 : ℝ) ≤ ℓ) :
    Real.log (N * A) ≤ m * ℓ ^ 2 := by
  have h2 : Real.log (4 * Z) ≤ ℓ := (Real.log_le_log (by linarith) hFourWindowLeLogScaleBase).trans hM
  have h4 : (2 * m + 1) * lq / d ≤ (2 * m + 1) * ℓ :=
    (div_le_self (mul_nonneg (by linarith) hLogModQNonneg) hd).trans (mul_le_mul_of_nonneg_left hlq (by linarith))
  exact log_enlarged_modulus_le_pow_twelve hN hA integerNodeProjectiveConv hX hNX h2 hLogProductTargetLe (by linarith) hℓ hm

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationParameterBounds
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationScaleConstruction

/-- Constructs a full scale, a matching one dimensional scale, and a geometric grid with compatibility at the prescribed enlarged scales. -/
theorem exists_paired_scales_and_grid {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)
    (ω : PrimeWeightDistribution) {primeWindowStart m : ℕ} {T η : ℝ} {K scaleErrorExponent gridPrecisionExponent secondWeightBound W windowWidthExponent : ℕ} (hT : 200 ≤ T) (hA1 : 1 ≤ scaleErrorExponent)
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
  have hProfileLeT : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ hSummationOrLowerBound h
  have hTimeScalePos : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hTargetNonzero n
  have hScaleLePositivePow : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := hProfileLeT 1 n h; rwa [pow_one] at this
  have hTopPowFourLeG : T ≤ T ^ secondWeightBound := hScaleLePositivePow secondWeightBound hBg
  have hTimeErrorComparison : (T ^ scaleErrorExponent)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ hTargetNonzero (hScaleLePositivePow scaleErrorExponent hA1)
  have hCellWeightUpperEstimate : (T ^ gridPrecisionExponent)⁻¹ ≤ ((T ^ scaleErrorExponent)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (hTimeScalePos _) (hProfileLeT _ _ (by omega))
  have hPrimeMassLeadsScaleBudget : (T ^ secondWeightBound / (T ^ scaleErrorExponent)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact hΛ
  obtain ⟨sc, hScalePrimeWeightsEq, hScaleDimensionEq, hBaseScaleEq, hInitialScaleErrorBound, hScaleGridToleranceEq, hInitialGLeExtended, hScaleWindowStartEq, hScaleWindowEndEq⟩ := exists_prime_weight_scale_data ω hPrimeSupportWindow (by omega)
    hPrimePowerLogBound (by linarith) hTopPowFourLeG (inv_pos.2 (hTimeScalePos scaleErrorExponent)) hTimeErrorComparison (inv_pos.2 (hTimeScalePos gridPrecisionExponent)) hCellWeightUpperEstimate hPrimeMassLeadsScaleBudget
  obtain ⟨sc₁, hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower, hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter⟩ := exists_prime_weight_scale_data ω hPrimeSupportWindow le_rfl
    (by rw [Nat.cast_one, one_mul]; exact hLogArgumentExpansion) (by linarith) hTopPowFourLeG (inv_pos.2 (hTimeScalePos scaleErrorExponent)) hTimeErrorComparison
    (inv_pos.2 (hTimeScalePos gridPrecisionExponent)) hCellWeightUpperEstimate hPrimeMassLeadsScaleBudget
  obtain ⟨g, hGridBetaPos, hGridEtaPos, hGridLengthEq⟩ : ∃ g : IsScaledIntegral, g.β = T ^ gridPrecisionExponent ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ gridPrecisionExponent, η, K, hTimeScalePos gridPrecisionExponent, hEtaPos, hMeshLeOneFiftieth⟩, rfl, rfl, rfl⟩
  have hEnlargedScaleCompatible : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ gridPrecisionExponent → (T ^ gridPrecisionExponent * T₀) ^ j ≤ T ^ W →
      (T ^ windowWidthExponent)⁻¹ ≤ (T₀ ^ j)⁻¹ → w.HasScaledFieldWindow j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    have hReplicationSlope := ShuktaAnalyticData.HasTripleDivisorWindow.mono w h4 hShortPrimeSupport
    refine ⟨?_, ?_, data_const_le_T.trans h1⟩
    · unfold HasScaledPrimeWindow
      rw [hGridLengthEq, hGridEtaPos, hGridBetaPos, hScaleWindowStartEq, hScalePrimeWeightsEq, hScaleWindowEndEq, Nat.floor_natCast]
      exact ⟨hScaleProductEstimate.trans h1, hExpGridEndpointLeScale.trans h1, h2, h3.trans hYW, h3.trans hWindowPowerLePrimeMass, rfl, hReplicationSlope.1, le_rfl⟩
    · rw [hScalePrimeWeightsEq, hScaleWindowStartEq, Nat.floor_natCast]; exact hReplicationSlope
  refine ⟨sc, sc₁, g, hScalePrimeWeightsEq, hScaleDimensionEq, hBaseScaleEq, hInitialScaleErrorBound, hScaleGridToleranceEq, hInitialGLeExtended, hScaleWindowStartEq, hScaleWindowEndEq, hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower,
    hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter, hGridBetaPos, hGridEtaPos, hGridLengthEq, hEnlargedScaleCompatible, fun j hj h3 => ?_⟩
  have hwl : w.HasScaledFieldWindow j sc g sc.T := by
    rw [hBaseScaleEq]
    exact hEnlargedScaleCompatible j T le_rfl (hProfileLeT _ _ (by omega)) h3 (inv_anti₀ (hTimeScalePos j) (hProfileLeT _ _ (by omega)))
  refine ⟨⟨⟨?_, ?_⟩, hwl.1⟩, hwl⟩
  · rw [hInitialScaleErrorBound, hBaseScaleEq]; exact inv_anti₀ (hTimeScalePos j) (hProfileLeT _ _ hj)
  · rw [hGridBetaPos, hScaleGridToleranceEq]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.AmplificationScaleConstruction
end
end
end

section
@[expose] public section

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
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ g b fun i _ => h i
  have up := isum fun i => (hr i).2
  have lo : (k : ℝ) ≤ W * 2 := by
    have h := isum fun i => neg_le_neg (hr i).1
    rw [sum_neg_distrib] at h
    linarith only [h]
  have hW := pos_of_mul_pos_left ((Nat.cast_pos.2 hk).trans_le lo) zero_le_two
  have hH : 0 ≤ H := sum_nonneg fun i _ => (hhi i).1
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
        have h : 1 ≤ m * ℓ := by nlinarith only [hℓ, hLogBoundLeMesh]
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
    linear_combination (norm := (dsimp [q]; field_simp; ring_nf; norm_num))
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
      refine sum_le_sum fun Q _ => ?_
      rw [← mul_add, add_right_comm, ← sum_add_distrib]
      have : 0 ≤ w Q := mul_nonneg (hSubgradBound Q).1 (log_nonneg (hq Q))
      dsimp [C]
      linear_combination w Q * (isum fun i => step i Q)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      dsimp [w, q]
      linear_combination (norm := (field_simp; linarith only)) k * a * C * hS1 + 5 * k * a / T * hS0
  let v := lq / d
  have hd0 := zero_lt_one.trans_le hd
  have hv := div_nonneg hLogModQNonneg hd0.le
  have hv' := (div_le_self hLogModQNonneg hd).trans hlq
  have hDA' : boxBoundA ≤ a * W * (scaleNNReal + v + (2 * ce + 3) * ℓ) + a * v * N + k * a * u := by
    refine hDA.trans_eq ?_
    simp only [W, N, v, mul_sum, sum_mul, mul_add, ← sum_add_distrib]
    congr 2
    funext i
    ring
  rw [sum_sub_distrib, ← sum_mul] at hNormOrOrbitWitness
  have hHm : H * m ≤ k * c * a := by
    apply (le_div_iff₀ hm).1
    simpa only [mul_div_assoc, ← mul_assoc] using isum fun i => (hhi i).2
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
  linear_combination (norm := (dsimp [F, v]; field_simp; linarith only)) F * (hX + hY) + hf +
    P / m * (k * a * (div_le_iff₀ hu0).1 hκ + idxType * u * a * lo) +
    F / m * (2 * u * hP + 200 * c * ℓ * hu + 10000000 * D * u ^ 2 * pow_le_pow_right₀ hl (by decide : 6 ≤ 8))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.PrimeDifferenceErrorBounds
end
end
