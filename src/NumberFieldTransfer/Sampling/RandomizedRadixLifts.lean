module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import DigitFiltration.Equivariance.PrimePowerActions
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import DigitFiltration.Projective.RationalSupportLimits
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Windows.InterpolationScales
public import NumberFieldTransfer.Scalars.PrimeComponents
public import DigitFiltration.Probability.SampleSpaces

/-! Constructs uniform randomized radix splits and kernel lifts with wraparound bounds and controls the resulting Frobenius pairing errors. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

/-- Retains each original low residue and supplies new high digits from the auxiliary modular coordinate. -/
def randomizedRadixResidue s {N N₁} (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) : modularBasisCoordinates D N₁ :=
  fun j ↦ (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

/-- Subtracts the randomized high digits from the original quotient in each coordinate. -/
def randomizedRadixQuotient s {N N₁} (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) : modularBasisCoordinates D (N / s) :=
  fun j ↦ (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem divisor_pos_of_nonzero_multiple {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h ↦ NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem radix_residue_val_eq {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s))
    (j : D) : (randomizedRadixResidue s x r j).val = (x j).val % s + s * (r j).val := by
  have div_quotient_ne_zero_of_dvd [NeZero N₁] : N₁ / s ≠ 0 := 
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (divisor_pos_of_nonzero_multiple hs₁)).ne'
  haveI : NeZero (N₁ / s) := ⟨div_quotient_ne_zero_of_dvd⟩
  have hs0 := divisor_pos_of_nonzero_multiple hs₁
  have hr := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s ≤ s * (N₁ / s) := by nlinarith
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

/-- The randomized radix split is a bijection between the original and split coordinate pairs when the radix divides the two moduli. -/
private theorem randomized_radix_split_bijective {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : modularBasisCoordinates D N × modularBasisCoordinates D (N₁ / s) ↦ (randomizedRadixResidue s p.1 p.2, randomizedRadixQuotient s p.1 p.2) := by
  have hs0 := divisor_pos_of_nonzero_multiple hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨y, t⟩ h
    have key (j : D) : x j = y j ∧ r j = t j := by
      have e := congrArg (fun p ↦ (p.1 j).val) h
      simp only [radix_residue_val_eq hs₁] at e
      have em : (x j).val % s = (y j).val % s := by
        simpa only [Nat.add_mul_mod_self_left, Nat.mod_mod] using congrArg (· % s) e
      have er : r j = t j := by
        apply ZMod.val_injective
        rw [em] at e
        exact Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e)
      have hq := congrArg (fun p ↦ p.2 j) h
      simp only [randomizedRadixQuotient, er, sub_left_inj] at hq
      have hb (a : ZMod N) : a.val / s < N / s := by
        rw [Nat.div_lt_iff_lt_mul hs0, Nat.div_mul_cancel hs]
        exact a.val_lt
      have ed := congrArg ZMod.val hq
      rw [ZMod.val_natCast_of_lt (hb _), ZMod.val_natCast_of_lt (hb _)] at ed
      exact ⟨ZMod.val_injective _ (ModularSampleArithmetic.nat_eq_of_mod_and_div_eq em ed), er⟩
    exact Prod.ext (funext fun j ↦ (key j).1) (funext fun j ↦ (key j).2)
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, key]

theorem radix_residue_val_mod_eq {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) (j : D) :
    (randomizedRadixResidue s x r j).val % s = (x j).val % s := by
  rw [radix_residue_val_eq hs₁]
  simp

/-- The randomized radix split is jointly uniform and preserves independence from any variable independent of its inputs. -/
theorem randomized_radix_split_uniform_indep {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)} (hL : IsLocallyUniform L)
    (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) {Θ : Type} {W : DigitSampleSpace → Θ} (hW : Indep (commonRefinement L R₁) W) :
    IsLocallyUniform (commonRefinement (fun ω ↦ randomizedRadixResidue s (L ω) (R₁ ω)) fun ω ↦ randomizedRadixQuotient s (L ω) (R₁ ω)) ∧
      Indep (commonRefinement (fun ω ↦ randomizedRadixResidue s (L ω) (R₁ ω)) fun ω ↦ randomizedRadixQuotient s (L ω) (R₁ ω)) W := by
  refine ⟨ModularSampleArithmetic.locally_uniform_comp_bijective
    (locally_uniform_pair_iff.mpr ⟨hL, hR, hOriginalAndRadixNoiseIndep⟩)
    (randomized_radix_split_bijective hs hs₁), ?_⟩
  exact Indep.mono hW (fun ω ω' h ↦ congrArg (fun p ↦ (randomizedRadixResidue s p.1 p.2, randomizedRadixQuotient s p.1 p.2)) h) (fun _ _ h ↦ h)

private theorem event_prob_le_sum_bound {P : DigitSampleSpace → Prop} {A : D → DigitSampleSpace → Prop}
    {B : ℝ} (hP : ∀ ω, P ω → ∃ j ∈ (Finset.univ : Finset D), A j ω)
    (hA : ∀ j, uniformEventProb (A j) ≤ B) : uniformEventProb P ≤ Fintype.card D * B := by
  refine (DigitProbability.uniform_event_prob_mono hP).trans
    ((ModularTranslation.fin_prob_exists_le_sum Finset.univ A).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ (α := D), ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ ↦ hA j

/-- The probability that the two randomized radix components fail to recombine as integral lifts is bounded by the basis size times the modulus ratio. -/
theorem radix_split_lift_error_prob_le (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)}
    (hL : IsLocallyUniform L) (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (L ω) ≠ liftModularBasisVector b (randomizedRadixResidue s (L ω) (R₁ ω)) + (s : O) * liftModularBasisVector b (randomizedRadixQuotient s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have radix_quotient_val_eq_of_no_borrow [NeZero N] {x : modularBasisCoordinates D N} {r : modularBasisCoordinates D (N₁ / s)} {j : D} (h : (r j).val ≤ (x j).val / s) : (randomizedRadixQuotient s x r j).val = (x j).val / s - (r j).val := by
    have hb :=
      (Nat.div_lt_iff_lt_mul (divisor_pos_of_nonzero_multiple hs)).2 (by rw [Nat.div_mul_cancel hs]
                                                                         exact (x j).val_lt)
    unfold randomizedRadixQuotient
    rw [← Nat.cast_sub h]
    exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)
  have uniform_zmod_val_lt_prob_le [NeZero N] : SharedLabelAssignment.uniformEventProb (fun a : ZMod N ↦ a.val < N₁) ≤ (N₁ : ℝ) / N := by
    unfold SharedLabelAssignment.uniformEventProb
    rw [ZMod.card]
    gcongr
    calc _ ≤ (Finset.range N₁).card := by
          refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
          intro a ha
          simp_all
      _ = N₁ := by simp
  have hsub : ∀ ω, liftModularBasisVector b (L ω) ≠ liftModularBasisVector b (randomizedRadixResidue s (L ω) (R₁ ω)) + (s : O) * liftModularBasisVector b (randomizedRadixQuotient s (L ω) (R₁ ω)) →
      ∃ j ∈ (Finset.univ : Finset D), (L ω j).val < N₁ := by
    intro ω hSideCondition
    by_contra hcon
    simp only [Finset.mem_univ, true_and, not_exists, not_lt] at hcon
    refine hSideCondition ?_
    have hle := fun c ↦
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [liftModularBasisVector, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    rw [radix_residue_val_eq hs₁, radix_quotient_val_eq_of_no_borrow (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    grind
  rw [mul_div_assoc]
  refine event_prob_le_sum_bound hsub fun j ↦ ?_
  rw [DigitProbabilityLemmas.event_prob_of_locally_uniform ((locally_uniform_pi_iff.mp hL).1 j)
    (fun a : ZMod N ↦ a.val < N₁)]
  exact uniform_zmod_val_lt_prob_le


end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

section
variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem prob_lift_translate_ne_add_le (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X)
    {t : DigitSampleSpace → O} (hi : Indep X t) {B} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (X ω) (t ω)) ≠ liftModularBasisVector b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  refine (ShuktaAnalysis.Field.prob_lift_translate_ne_add_le b hX hi (B := ⌊B⌋₊) ?_).trans ?_
  · intro ω
    exact Finset.sup_le fun j _ ↦ Nat.le_floor (by simpa using hB ω j)
  · cases isEmpty_or_nonempty D with
    | inl h => simp [Fintype.card_eq_zero]
    | inr h =>
      obtain ⟨j⟩ := h
      gcongr
      exact Nat.floor_le (le_trans (abs_nonneg _) (hB default j))

end

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularCoordinateCasts

theorem modular_sample_eval_heq {m n} (hmn : m = n) {F : DigitSampleSpace → modularBasisCoordinates D m} {G : DigitSampleSpace → modularBasisCoordinates D n} (h : HEq F G) o :
    HEq (F o) (G o) := by
  aesop

theorem lift_modular_vector_eq_of_heq {O} [CommRing O] (b : Module.Basis D ℤ O) {m n} (hmn : m = n) {x : modularBasisCoordinates D m}
    {y : modularBasisCoordinates D n} (h : HEq x y) : liftModularBasisVector b x = liftModularBasisVector b y := by
  aesop

end ModularCoordinateCasts

/-- Replaces one modular sample and updates its index modulus while retaining the other samples with the appropriate casts. -/
def updateModularSample {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) α₀ {M} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    ∀ α, DigitSampleSpace → modularBasisCoordinates D (Function.update N α₀ M α) := fun α ↦
  if h : α = α₀ then cast (by simp_all) X
  else cast (by simp_all) (fixedEntryIndex α)

def externalCoordinates {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) : DigitSampleSpace → ∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α) :=
  fun o α ↦ fixedEntryIndex α o

theorem updated_modulus_ne_zero (N : κ → ℕ) [∀ α, NeZero (N α)] α₀ (M : ℕ) [NeZero M] α :
    NeZero (Function.update N α₀ M α) := by
  grind

theorem update_modular_sample_of_ne_heq {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) {α : κ}
    (h : α ≠ α₀) : HEq (updateModularSample fixedEntryIndex α₀ X α) (fixedEntryIndex α) := by simp [updateModularSample, h]

theorem update_modular_sample_self_heq {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    HEq (updateModularSample fixedEntryIndex α₀ X α₀) X := by simp [updateModularSample]

theorem lift_updated_sample_at_index {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α))
    (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    (fun o ↦ liftModularBasisVector b (updateModularSample fixedEntryIndex α₀ X α₀ o)) = fun o ↦ liftModularBasisVector b (X o) := by
  funext o
  exact ModularCoordinateCasts.lift_modular_vector_eq_of_heq b (Function.update_self α₀ M N)
    (ModularCoordinateCasts.modular_sample_eval_heq (Function.update_self α₀ M N) (update_modular_sample_self_heq fixedEntryIndex α₀ X) o)

theorem uniform_coordinate_partition {N : κ → ℕ} [∀ α, NeZero (N α)] {fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)} (α₀ : κ)
    (h : IsLocallyUniform fun o α ↦ fixedEntryIndex α o) : IsLocallyUniform (commonRefinement (fixedEntryIndex α₀) (externalCoordinates fixedEntryIndex α₀)) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt α₀ fun α ↦ modularBasisCoordinates D (N α))

theorem uniform_update_and_aux_of_external {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : DigitSampleSpace → modularBasisCoordinates D M} {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement (commonRefinement X Z) (externalCoordinates fixedEntryIndex α₀))) :
    haveI := updated_modulus_ne_zero N α₀ M
    IsLocallyUniform fun o ↦ ((fun α ↦ updateModularSample fixedEntryIndex α₀ X α o), Z o) := by
  haveI := updated_modulus_ne_zero N α₀ M
  have hO : ∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α) = modularBasisCoordinates D (Function.update N α₀ M α) := by simp_all
  let E : (modularBasisCoordinates D M × Γ) × (∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α)) ≃
      (∀ α, modularBasisCoordinates D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast (by simp)) (Equiv.piCongrRight fun α ↦ Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α ↦ modularBasisCoordinates D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  convert (DigitProbabilityLemmas.locally_uniform_comp_equiv h E) using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (ModularCoordinateCasts.modular_sample_eval_heq (Function.update_self α M N) (update_modular_sample_self_heq fixedEntryIndex α X) o).trans ?_
    aesop
  · refine (ModularCoordinateCasts.modular_sample_eval_heq (Function.update_of_ne hα M N) (update_modular_sample_of_ne_heq fixedEntryIndex α₀ X hα) o).trans ?_
    aesop

theorem uniform_update_of_external {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : DigitSampleSpace → modularBasisCoordinates D M} (h : IsLocallyUniform (commonRefinement X (externalCoordinates fixedEntryIndex α₀))) :
    haveI := updated_modulus_ne_zero N α₀ M
    IsLocallyUniform fun o α ↦ updateModularSample fixedEntryIndex α₀ X α o := by
  haveI := updated_modulus_ne_zero N α₀ M
  refine DigitProbabilityLemmas.locally_uniform_fst_of_pair (uniform_update_and_aux_of_external fixedEntryIndex α₀ (Z := fun _ ↦ ()) ?_)
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv h
    (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.refl _))

theorem uniform_of_fiberwise_coordinate_update {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ)
    {X : DigitSampleSpace → modularBasisCoordinates D (N α₀)} (h : IsLocallyUniform (commonRefinement X (externalCoordinates fixedEntryIndex α₀))) :
    IsLocallyUniform fun o α ↦ Function.update fixedEntryIndex α₀ X α o := by
  convert (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt α₀ fun α ↦ modularBasisCoordinates D (N α)).symm) using 1
  aesop

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling
namespace ShuktaAnalysis.Field.ModularKernelLifts
open Shukta DigitFiltrations ShuktaAnalysis.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularCoordinateCongruences

theorem basis_repr_nat_mul (b : Module.Basis D ℤ O) (q : ℕ) t j :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by simp
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem modular_basis_repr_sub (b : Module.Basis D ℤ O) q t t' :
    reduceBasisCoords b q (t - t') = reduceBasisCoords b q t - reduceBasisCoords b q t' := map_sub (reduceBasisCoordsHom b q) t t'

theorem modular_repr_eq_iff_sub_eq_mul (b : Module.Basis D ℤ O) q t t' :
    reduceBasisCoords b q t = reduceBasisCoords b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← sub_eq_zero, ← modular_basis_repr_sub, reduce_basis_coords_eq_zero_iff, Ideal.mem_span_singleton']
  simp only [mul_comm, eq_comm]

theorem modular_repr_mul_congr (b : Module.Basis D ℤ O) {q : ℕ} π {t t'}
    (h : reduceBasisCoords b q t = reduceBasisCoords b q t') : reduceBasisCoords b q (π * t) = reduceBasisCoords b q (π * t') := by
  obtain ⟨e, he⟩ := (modular_repr_eq_iff_sub_eq_mul b q t t').1 h
  rw [modular_repr_eq_iff_sub_eq_mul]
  exact ⟨π * e, by grind⟩

theorem reduce_basis_coords_lift (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : modularBasisCoordinates D q) :
    reduceBasisCoords b s (liftModularBasisVector b y) = fun j ↦ ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (liftModularBasisVector b y) j : ℤ) : ZMod s) = _
  rw [basis_repr_lift_modular_vector, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem reduce_lift_translate_repr_of_dvd (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : modularBasisCoordinates D q) t :
    reduceBasisCoords b s (liftModularBasisVector b (translateModularCoords b x t)) = reduceBasisCoords b s (liftModularBasisVector b x + t) := by
  rw [reduce_basis_coords_lift b h, reduce_basis_coords_add, reduce_basis_coords_lift b h]
  funext j
  simp [translateModularCoords, reduceBasisCoords, map_add, map_intCast]

theorem reduce_lift_sub_repr_of_dvd (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) r a :
    reduceBasisCoords b s (liftModularBasisVector b (r - reduceBasisCoords b q a)) = reduceBasisCoords b s (liftModularBasisVector b r - a) := by
  rw [reduce_basis_coords_lift b h, modular_basis_repr_sub, reduce_basis_coords_lift b h]
  funext j
  simp [reduceBasisCoords, map_sub, map_intCast]

open Classical in
/-- The fibers of multiplication by a kernel generator in modular coordinates have the zero-fiber size on the reduction kernel and are empty elsewhere. -/
theorem card_modular_mul_fiber_eq_of_kernel {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hRefinementBound : s ∣ ρ) w :
    (Finset.univ.filter fun r : modularBasisCoordinates D ρ ↦ reduceBasisCoords b s (π * liftModularBasisVector b r) = reduceBasisCoords b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : modularBasisCoordinates D ρ ↦ reduceBasisCoords b s (π * liftModularBasisVector b r) = 0).card
      else 0 := by
  split_ifs with hw
  · obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 (by rw [hπ]
                                                    simpa)
    have hwa : reduceBasisCoords b s w = reduceBasisCoords b s (π * a) := by
      have he : reduceBasisCoords b s (e * (s : O)) = 0 := by
        rw [← reduce_basis_coords_zero b s, modular_repr_eq_iff_sub_eq_mul]
        exact ⟨e, by ring⟩
      rw [← hae, reduce_basis_coords_add, he, add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (reduceBasisCoords b ρ a)) fun r ↦ ?_
    simp 
    rw [modular_repr_mul_congr b π (reduce_lift_sub_repr_of_dvd b hRefinementBound r a),       mul_sub, modular_basis_repr_sub, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    obtain ⟨f, hf⟩ := (modular_repr_eq_iff_sub_eq_mul b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨liftModularBasisVector b r, f, by grind⟩
    simp_all

end ModularCoordinateCongruences

open ModularCoordinateCongruences

open Classical in
/-- The two-stage modular lift has a common fiber size over outputs with the prescribed residue and has empty fibers over all other outputs. -/
theorem exists_uniform_kernel_lift_fiber_card {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) (hRefinementBound : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : modularBasisCoordinates D N₁) (c : modularBasisCoordinates D N),
      (Finset.univ.filter fun hSecondFlatRepresentative : modularBasisCoordinates D ρ × modularBasisCoordinates D M ↦
        reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b hSecondFlatRepresentative.1)) + (s : O) * liftModularBasisVector b hSecondFlatRepresentative.2) = c).card =
        if ι (liftModularBasisVector b c) = ι (liftModularBasisVector b x) then K₀ else 0 := by
  have card_modular_coset_lifts_eq_indicator (u : O) (c : modularBasisCoordinates D N) :
      (Finset.univ.filter fun z : modularBasisCoordinates D M ↦
        reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z) = c).card =
      if reduceBasisCoords b s u = reduceBasisCoords b s (liftModularBasisVector b c) then 1 else 0 := by
    let d (j : D) := (c j).val - b.repr u j
    have hs : (s : ℤ) ≠ 0 := by aesop
    have hNM' : (N : ℤ) = s * M := by exact_mod_cast hNM
    have key (z : modularBasisCoordinates D M) :
        reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z) = c ↔
        ∀ j, (N : ℤ) ∣ d j - s * (z j).val := by
      rw [funext_iff]
      refine forall_congr' fun j ↦ ?_
      rw [show (d j - s * (z j).val) = ((c j).val : ℤ) - (b.repr u j + s * (z j).val) by dsimp [d]; ring,
        ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [reduceBasisCoords, basis_repr_nat_mul, basis_repr_lift_modular_vector]
    have hlow : reduceBasisCoords b s u = reduceBasisCoords b s (liftModularBasisVector b c) ↔
        ∀ j, (s : ℤ) ∣ d j := by
      simp only [funext_iff, reduceBasisCoords, basis_repr_lift_modular_vector, ZMod.intCast_eq_intCast_iff_dvd_sub, d]
    split_ifs with hc
    · rw [Finset.card_eq_one]
      let k (j : D) := d j / s
      refine ⟨fun j ↦ (k j : ZMod M), ?_⟩
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, key, funext_iff]
      refine forall_congr' fun j ↦ ?_
      rw [show d j = (s : ℤ) * k j from (Int.mul_ediv_cancel' (hlow.mp hc j)).symm,
        ← mul_sub, hNM', mul_dvd_mul_iff_left hs, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [eq_comm]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hz
      refine hc (hlow.mpr fun j ↦ ?_)
      have e := dvd_trans (show (s : ℤ) ∣ N from ⟨M, hNM'⟩) ((key z).mp hz j)
      simpa using dvd_add e (dvd_mul_right (s : ℤ) ((z j).val : ℤ))
  refine ⟨(Finset.univ.filter fun r : modularBasisCoordinates D ρ ↦ reduceBasisCoords b s (π * liftModularBasisVector b r) = 0).card, fun x c ↦ ?_⟩
  have e1 : ∀ r : modularBasisCoordinates D ρ,
      (∑ z : modularBasisCoordinates D M, if reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b r)) + (s : O) * liftModularBasisVector b z) = c then 1 else 0) =
        if reduceBasisCoords b s (π * liftModularBasisVector b r) = reduceBasisCoords b s (liftModularBasisVector b c - liftModularBasisVector b x) then 1 else 0 := by
    intro r
    rw [← Finset.card_filter, card_modular_coset_lifts_eq_indicator]
    exact if_congr (by
      rw [reduce_lift_translate_repr_of_dvd b hRadixDvdIntermediateModulus, reduce_basis_coords_add, modular_basis_repr_sub, eq_sub_iff_add_eq, add_comm]) rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ ↦ e1 r,
    ← Finset.card_filter, card_modular_mul_fiber_eq_of_kernel b ι hπ hRefinementBound, map_sub, sub_eq_zero]


namespace ScaledLiftCoordinates

theorem card_modular_wrap_le_abs_shift {s M N₁ : ℕ} [NeZero M] (hRadixDvdIntermediateModulus : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M ↦ s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M ↦ s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := hRadixDvdIntermediateModulus
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M ↦ s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ c.val) ?_ ?_
    · intro c hc
      have hc' := (Finset.mem_filter.1 hc).2
      have hMk : M < k + c.val + 1 := by
        nlinarith
      grind
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end ScaledLiftCoordinates

open ScaledLiftCoordinates ModularTranslation in
/-- An independent uniform high-digit shift produces a wrap with probability at most the basis size times the intermediate-to-final modulus ratio. -/
theorem scaled_lift_wrap_prob_le (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁} {T : DigitSampleSpace → O} {Z' : DigitSampleSpace → modularBasisCoordinates D M}
    (integerNodeProjectiveConv : IsLocallyUniform Z') (hi : Indep Z' fun ω ↦ (X₁ ω, T ω)) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω))) ≠
      liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · simp_all
    simp_all
  have hCoordinateErrorBound : ∀ j, uniformEventProb (fun ω ↦ s * M ≤ (translateModularCoords b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    refine (DigitProbability.eventProb_le_uniform_fiber_card (uniform_of_distinct_digit_coordinates integerNodeProjectiveConv j) (hi.mono (fun ω ω' h ↦ by simp_all) (fun ω ω' h ↦ h))
      (fun guardedStatusWeight c ↦ s * M ≤ (translateModularCoords b guardedStatusWeight.1 guardedStatusWeight.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω ↦ card_modular_wrap_le_abs_shift hRadixDvdIntermediateModulus hs (ZMod.val_lt (translateModularCoords b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div hRadixDvdIntermediateModulus (by positivity), hNM, Nat.cast_mul]
    field_simp
  rw [mul_div_assoc]
  refine event_prob_le_sum_bound (A := fun j ω ↦ s * M ≤
    (translateModularCoords b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ?_ hCoordinateErrorBound
  intro ω hω
  by_contra hc
  apply hω
  set u := liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω) with hu
  conv_rhs => rw [← b.sum_repr u]
  unfold liftModularBasisVector reduceBasisCoords
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrepr : b.repr u j = ((translateModularCoords b (X₁ ω) (T ω) j).val : ℤ) + s * (Z' ω j).val := by
    rw [hu, map_add, Finsupp.add_apply, basis_repr_nat_mul, basis_repr_lift_modular_vector, basis_repr_lift_modular_vector]
  have hlt : (b.repr u j) < N := by
    rw [hrepr]
    exact_mod_cast (show _ < N by grind)
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (by rw [hrepr]; positivity) hlt]


end ShuktaAnalysis.Field.ModularKernelLifts
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations
open Shukta.DigitFiltrations.DigitProbability Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem map_eq_of_modular_repr_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t'} (h : reduceBasisCoords b q t = reduceBasisCoords b q t') : ι t = ι t' := by
  have h' : reduceBasisCoords b q (t - t') = 0 := by
    simpa only [reduce_basis_coords_hom_apply, h, sub_self] using map_sub (reduceBasisCoordsHom b q) t t'
  have hk := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq) ((reduce_basis_coords_eq_zero_iff b q _).mp h')
  simpa [RingHom.mem_ker, map_sub, sub_eq_zero] using hk

private theorem kernel_generators_mem_of_span_eq {K : Type} [CommRing K] {ι : O →+* K} {π} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  bound

private theorem nat_multiple_mem_reduction_kernel {K : Type} [CommRing K] {ι : O →+* K} {s} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  simp_all

private theorem map_lifts_eq_of_low_digits_eq {K : Type} [CommRing K] (ι : O →+* K) b {s}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q'} {x : modularBasisCoordinates D q} {l : modularBasisCoordinates D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (liftModularBasisVector b x) = ι (liftModularBasisVector b l) := by
  apply map_eq_of_modular_repr_eq ι b hs
  funext j
  simp [reduceBasisCoords, basis_repr_lift_modular_vector]
  simp_all

private theorem map_lift_modular_repr_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) t : ι (liftModularBasisVector b (reduceBasisCoords b q t)) = ι t :=
  map_eq_of_modular_repr_eq ι b hq (reduce_basis_coords_lift b _)

private theorem map_modular_translate_of_modulus_mem_ker {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : modularBasisCoordinates D q) t : ι (liftModularBasisVector b (translateModularCoords b x t)) = ι (liftModularBasisVector b x) + ι t := by
  rw [← map_add]
  apply map_eq_of_modular_repr_eq ι b hq
  rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift]
  rfl

/-- Adds the two kernel shifts to the input modular vector and returns the coordinates modulo the final modulus. -/
def randomizedKernelLift (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M} (x : modularBasisCoordinates D N₁) (r : modularBasisCoordinates D ρ)
    (z : modularBasisCoordinates D M) :=
  reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b r)) + (s : O) * liftModularBasisVector b z)

/-- When the low coordinates agree, the randomized kernel lift has the residue of the specified comparison vector. -/
theorem kernel_lift_reduction_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {x : modularBasisCoordinates D N₁}
    {l : modularBasisCoordinates D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : modularBasisCoordinates D ρ)
    (z : modularBasisCoordinates D M) : ι (liftModularBasisVector b (randomizedKernelLift b π s N x r z)) = ι (liftModularBasisVector b l) := by
  obtain ⟨hKernelGeneratorCondition, hsk⟩ := kernel_generators_mem_of_span_eq hπ
  have hUniformIndexBounds := nat_multiple_mem_reduction_kernel hsk (⟨M, hNM⟩)
  unfold randomizedKernelLift
  rw [map_lift_modular_repr_eq ι b hUniformIndexBounds, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    map_modular_translate_of_modulus_mem_ker ι b (nat_multiple_mem_reduction_kernel hsk hRadixDvdIntermediateModulus), map_mul, RingHom.mem_ker.mp hKernelGeneratorCondition, zero_mul, add_zero]
  exact map_lifts_eq_of_low_digits_eq ι b hsk hx

open Classical in
private theorem event_prob_of_constant_fiber {Γ Δ : Type} [Fintype Γ]
    {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (hi : Indep E Z)
    (P : Δ → Γ → Prop) (Q : Δ → Prop) (k : ℕ)
    (hf : ∀ z, (Finset.univ.filter (P z)).card = if Q z then k else 0) :
    uniformEventProb (fun ω ↦ P (Z ω) (E ω)) =
      (k : ℝ) / Fintype.card Γ * uniformEventProb (fun ω ↦ Q (Z ω)) := by
  obtain ⟨s, hs⟩ := exists_finset_cover_of_local hi.2.1
  rw [eventProb_eq_uniform_slice_average hE hi P, Fintype.expect_eq_sum_div_card,
    Finset.sum_congr rfl (fun c _ ↦ (uniform_event_prob_comp_equiv hi.2.1 (fun z ↦ P z c) hs).trans
      (Finset.sum_filter _ _)), Finset.sum_comm, uniform_event_prob_comp_equiv hi.2.1 Q hs,
    div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hf]
  split_ifs <;> simp

/-- The randomized kernel lift is uniform and independent of the external sample when its starting residue has the stated independence. -/
theorem kernel_lift_uniform_and_indep {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) (hRefinementBound : s ∣ ρ)
    {L : DigitSampleSpace → modularBasisCoordinates D N} (hL : IsLocallyUniform L) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : DigitSampleSpace → modularBasisCoordinates D ρ} {Z' : DigitSampleSpace → modularBasisCoordinates D M} (hKernelNoisePairUniform : IsLocallyUniform fun ω ↦ (R ω, Z' ω)) {Δ : Type} {W : DigitSampleSpace → Δ}
    (hW : Loc W) (hi : Indep (fun ω ↦ (R ω, Z' ω)) (fun ω ↦ (W ω, L ω, X₁ ω)))
    (hResidueIndepExternal : Indep (fun ω ↦ ι (liftModularBasisVector b (L ω))) W) :
    IsLocallyUniform (fun ω ↦ randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω ↦ randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨hKernelGeneratorCondition, hsk⟩ := kernel_generators_mem_of_span_eq hπ
  have hUniformIndexBounds := nat_multiple_mem_reduction_kernel hsk (⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := ModularKernelLifts.exists_uniform_kernel_lift_fiber_card ι b hπ hNM hRadixDvdIntermediateModulus hRefinementBound (D := D)
  let Y ω := randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)
  let residue (c : modularBasisCoordinates D N) := ι (liftModularBasisVector b c)
  let sourceResidue (x : modularBasisCoordinates D N₁) := ι (liftModularBasisVector b x)
  have hK (x : modularBasisCoordinates D N₁) (c : modularBasisCoordinates D N) :
      (Finset.univ.filter fun e : modularBasisCoordinates D ρ × modularBasisCoordinates D M ↦ randomizedKernelLift b π s N x e.1 e.2 = c).card =
        if residue c = sourceResidue x then K₀ else 0 := hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p ↦ p.2.2)
  have hr (ω : DigitSampleSpace) : sourceResidue (X₁ ω) = residue (L ω) :=
    map_lifts_eq_of_low_digits_eq ι b hsk (hX ω)
  have hY : Loc Y := (hX₁.commonRefinement hKernelNoisePairUniform.1).comp
    (fun p ↦ randomizedKernelLift b π s N p.1 p.2.1 p.2.2)
  have hm (c : modularBasisCoordinates D N) : uniformEventProb (fun ω ↦ Y ω = c) =
      (K₀ : ℝ) / Fintype.card (modularBasisCoordinates D ρ × modularBasisCoordinates D M) *
        uniformEventProb (fun ω ↦ residue c = residue (L ω)) := by
    simpa only [Y, hr] using event_prob_of_constant_fiber hKernelNoisePairUniform
      (indep_of_right_factor hi (fun _ _ he ↦ congrArg (fun p ↦ p.2.2) he))
      (fun x e ↦ randomizedKernelLift b π s N x e.1 e.2 = c) (fun x ↦ residue c = sourceResidue x) K₀ (fun x ↦ by
        convert hK x c using 1
        congr 1
        ext
        simp)
  have hAdditivityLaw : ∀ a a' : modularBasisCoordinates D N, ι (liftModularBasisVector b (a + a')) = ι (liftModularBasisVector b a) + ι (liftModularBasisVector b a') := by
    intro a a'
    rw [← map_add]
    apply map_eq_of_modular_repr_eq ι b hUniformIndexBounds
    rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift, reduce_basis_coords_lift]
  have h0 : residue 0 = 0 := by simp [residue, liftModularBasisVector]
  have hpr (c : modularBasisCoordinates D N) :
      uniformEventProb (fun ω ↦ residue c = residue (L ω)) =
        uniformEventProb (fun ω ↦ residue 0 = residue (L ω)) := by
    rw [event_prob_of_locally_uniform hL (fun l ↦ residue c = residue l),
      event_prob_of_locally_uniform hL (fun l ↦ residue 0 = residue l)]
    unfold SharedLabelAssignment.uniformEventProb
    congr 1
    exact_mod_cast Finset.card_equiv (Equiv.subRight c) fun l ↦ by
      have h := hAdditivityLaw (l - c) c
      rw [sub_add_cancel] at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
      change residue c = residue l ↔ residue 0 = residue (l - c)
      change residue l = residue (l - c) + residue c at h
      rw [h0]
      constructor
      · intro e
        linear_combination h + e
      · intro e
        linear_combination -h + e
  refine ⟨⟨hY, fun c ↦ ?_⟩, hY, hW, fun c w ↦ ?_⟩
  · have he (d : modularBasisCoordinates D N) :
        uniformEventProb (fun ω ↦ Y ω = d) = uniformEventProb (fun ω ↦ Y ω = 0) := by rw [hm, hm, hpr]
    have hs := sum_fiber_dens_eq_one hY (s := Finset.univ) fun _ ↦ Finset.mem_univ _
    simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    change uniformEventProb (fun ω ↦ Y ω = c) = _
    rw [he, eq_div_iff (by positivity)]
    linarith
  · have hj := event_prob_of_constant_fiber hKernelNoisePairUniform hi
      (fun y e ↦ randomizedKernelLift b π s N y.2.2 e.1 e.2 = c ∧ y.1 = w)
      (fun y ↦ residue c = sourceResidue y.2.2 ∧ y.1 = w) K₀ (fun y ↦ by
        by_cases hw : y.1 = w <;> simp [hw, hK])
    change uniformEventProb (fun ω ↦ Y ω = c ∧ W ω = w) = _
    rw [show uniformEventProb (fun ω ↦ Y ω = c ∧ W ω = w) = _ from by simpa only [Y, hr] using hj,
      eventProb_indep_and_value_eq_mul hResidueIndepExternal (fun z ↦ residue c = z), ← mul_assoc, ← hm]

/-- Bounds the probability that the lifted randomized kernel representative differs from the sum of the intermediate lift and the scaled high digits. -/
theorem kernel_lift_wrap_prob_le (b : Module.Basis D ℤ O) π {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁} {R : DigitSampleSpace → modularBasisCoordinates D ρ} {Z' : DigitSampleSpace → modularBasisCoordinates D M}
    (integerNodeProjectiveConv : IsLocallyUniform Z') (hi : Indep Z' fun ω ↦ (X₁ ω, R ω)) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      liftModularBasisVector b (translateModularCoords b (X₁ ω) (π * liftModularBasisVector b (R ω))) + (s : O) * liftModularBasisVector b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  ModularKernelLifts.scaled_lift_wrap_prob_le b hNM hRadixDvdIntermediateModulus integerNodeProjectiveConv
    (indep_of_right_factor hi fun ω ω' h ↦ by simp_all)

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

/-- Bounds the combined norm and approximation terms in the shift estimate by the comparison base to power negative thirty-one. -/
theorem shift_error_terms_le_base_neg_pow {comparisonBase β tripleWindowVariable nN placedSectionNormSq : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 1 ≤ β) (hLocalRealizationWitness : β ≤ tripleWindowVariable) (hScalarNeZero : 0 ≤ nN)
    (hN : nN ≤ comparisonBase ^ 6) (hDistinguishedDigitCondition : 0 ≤ placedSectionNormSq) (hU : placedSectionNormSq ≤ comparisonBase ^ 6) :
    comparisonBase ^ (-40 : ℤ) * (nN + placedSectionNormSq) / 2 + 12 * (β * comparisonBase ^ (-140 : ℤ)) / ((comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable) +
      2 * comparisonBase ^ (-200 : ℤ) / comparisonBase ^ (-40 : ℤ) ≤ comparisonBase ^ (-31 : ℤ) := by
  have hTargetNonzero : 0 < comparisonBase := by linarith
  have hSummationOrLowerBound : 1 ≤ comparisonBase := by linarith
  have hFiniteProbeScaleSign : 0 < tripleWindowVariable := by linarith
  have hp := fun k ↦ zpow_pos hTargetNonzero k
  have h1 : comparisonBase ^ (-40 : ℤ) * (nN + placedSectionNormSq) / 2 ≤ comparisonBase ^ (-34 : ℤ) := by
    have hTerminalRelation : comparisonBase ^ (-40 : ℤ) * comparisonBase ^ (6 : ℕ) = comparisonBase ^ (-34 : ℤ) := by
      field_simp
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * comparisonBase ^ (-140 : ℤ)) / ((comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable) ≤ 12 * comparisonBase ^ (-60 : ℤ) := by
    have hsq : (comparisonBase ^ (-40 : ℤ)) ^ 2 * comparisonBase ^ (-60 : ℤ) = comparisonBase ^ (-140 : ℤ) := by
      field_simp
    have hq : 0 < (comparisonBase ^ (-40 : ℤ)) ^ 2 * comparisonBase ^ (-60 : ℤ) := by
      simp_all
    rw [div_le_iff₀ (by
      simp_all), ← hsq]
    nlinarith
  have h3 : 2 * comparisonBase ^ (-200 : ℤ) / comparisonBase ^ (-40 : ℤ) = 2 * comparisonBase ^ (-160 : ℤ) := by
    field_simp
  have hSPow60Bound : comparisonBase ^ (-60 : ℤ) ≤ comparisonBase ^ (-34 : ℤ) := zpow_le_zpow_right₀ hSummationOrLowerBound (by norm_num)
  have hBaseNegPowOneSixtyLeThirtyFour : comparisonBase ^ (-160 : ℤ) ≤ comparisonBase ^ (-34 : ℤ) := zpow_le_zpow_right₀ hSummationOrLowerBound (by norm_num)
  have h31 : comparisonBase ^ (3 : ℕ) * comparisonBase ^ (-34 : ℤ) = comparisonBase ^ (-31 : ℤ) := by
    field_simp
  have hc := pow_le_pow_left₀ (by norm_num) hT 3
  have hAuxiliaryPowerEstimate : (15 : ℝ) ≤ comparisonBase ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right hAuxiliaryPowerEstimate (hp (-34)).le
  linarith

/-- A lower bound on the mesh size gives a lower bound on beta times one minus the exponential of the negative mesh. -/
theorem beta_div_twice_base_le_exp_gap {comparisonBase η β} (hT : 0 < comparisonBase) (hη : comparisonBase⁻¹ ≤ η) (hLogarithmicWidthBound : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * comparisonBase) ≤ (1 - Real.exp (-η)) * β := by
  have hEtaPos := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have he : β / (2 * comparisonBase) = (comparisonBase⁻¹ / 2) * β := by
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (by
    rw [Real.exp_neg]
    linarith) hβ

theorem twice_base_neg_pow_le_succ_zpow {comparisonBase : ℝ} (hT : 2 ≤ comparisonBase) : 2 * comparisonBase ^ (-31 : ℤ) ≤ comparisonBase ^ (-30 : ℤ) := by
  have h0 : 0 < comparisonBase := by linarith
  calc
    _ ≤ comparisonBase ^ (1 : ℤ) * comparisonBase ^ (-31 : ℤ) := by rw [zpow_one]; gcongr
    _ = _ := by rw [← zpow_add₀ h0.ne']; norm_num

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open scoped NNReal
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_slopes_insert_update {Λ : IsAdmissibleReindexing K} {N : Finset (OnePoint K)} {s : OnePoint K} (hs : s ∉ N)
    (z : OnePoint K → M.F) (x : M.F) (ξ : CompletedFamilyFiltration Λ M) [DecidableEq (OnePoint K)] :
    CompletedFamilyFiltration.divisorDegree (insert s N) (Function.update z s x) ξ = CompletedFamilyFiltration.divisorDegree N z ξ + CompletedFamilyFiltration.asymptoticJetPairing s x ξ := by
  unfold CompletedFamilyFiltration.divisorDegree
  rw [Finset.sum_insert hs, Function.update_self]
  rw [(Finset.sum_congr rfl fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)])]
  ring

/-- Bounds the scalar gap by ten times the error using the finite cardinality lower bound and the infinity scale restriction. -/
theorem scalar_probe_gap_le_ten_error {L H q δ o G c : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hH : H ≤ q * L / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ho : 0 ≤ o) (hqc : q * c ≤ G) (hG : L * G ≤ 2 * (1 + δ) * o * L + H * ((1 + δ) * o + c)) : c ≤ 10 * o := by
  by_contra hc
  push_neg at hc
  have hScalarSignOrAnnihilation : 0 < q := by linarith
  have h1 := mul_lt_mul_of_pos_left hc hScalarSignOrAnnihilation
  have h2 : 0 ≤ (q - 1) * o := by positivity
  have hX : 0 < q * c / 2 - 2 * (1 + δ) * o - q * (1 + δ) * o / 2 := by nlinarith
  have hTerminalRelation : H * ((1 + δ) * o + c) ≤ q * L / 2 * ((1 + δ) * o + c) :=
    by bound
  nlinarith

/-- Combines scalar probe inequalities to bound the comparison pairing by the reference pairing plus norm and approximation errors. -/
theorem pairing_le_of_scalar_probe_bounds {L δ o o₁ N U e P sourceWitnessNormSq targetWitnessNormSq baseProbePairing S combinedProbeUpper : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ho : 0 ≤ o)
    (ho₁ : 0 ≤ o₁) (ha : δ * L * N - o ≤ baseProbePairing)
    (hb : L * (δ * L) * e - (δ * L) ^ 2 * N / 2 - L * o - L ^ 2 * o₁ / 2 ≤ L * S)
    (hc : combinedProbeUpper ≤ δ * L * (N + (sourceWitnessNormSq + δ ^ 2 * targetWitnessNormSq + 2 * δ * P)) / 2) (hd : baseProbePairing + δ * S - combinedProbeUpper ≤ 10 * o)
    (he : sourceWitnessNormSq ≤ N + o₁) (hf : targetWitnessNormSq ≤ U + o₁) :
    e ≤ P + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ := by
  have p1 := mul_le_mul_of_nonneg_left hd hL.le
  have p2 := mul_le_mul_of_nonneg_left ha hL.le
  have hFirstComponentRelation := mul_le_mul_of_nonneg_left hb hδ.le
  have hSecondComponentBound := mul_le_mul_of_nonneg_left hc hL.le
  have hVertexProductBound := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ δ * L * L / 2)
  have hDecayOrScaledComparison := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ δ ^ 3 * L ^ 2 / 2)
  have seven_le_prime : 0 ≤ (1 - δ) * o * L := by positivity
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hCombinedNormErrorFactorNonneg : 0 ≤ δ * L ^ 2 * o₁ * (1 - δ ^ 2 / 2) := by bound
  have key : L * (δ ^ 2 * L * e) ≤ L * (δ ^ 2 * L * (P + δ * (N + U) / 2) + 12 * o + 2 * δ * L * o₁) := by
    nlinarith
  have hDerivedComparison := le_of_mul_le_mul_left key hL
  have hpos : 0 < δ ^ 2 * L := by positivity
  have hCombinedRatioBound : 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ = (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    field_simp
  rw [add_assoc, hCombinedRatioBound]
  have : e - (P + δ * (N + U) / 2) ≤ (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- Finite residue and infinity slope bounds control the common fiber pairing in terms of the witness pairing and explicit errors. -/
theorem pairing_le_of_finite_slope_probes (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (tripleWindowVariable HI δ : ℝ≥0) (hLocalRealizationWitness : 0 < tripleWindowVariable) (hFirstDigitEntropy : 0 < HI) (hInfinityScaleLeHalfFiniteTotal : (HI : ℝ) ≤ V.card * tripleWindowVariable / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' infinityProbeFiltration : M.F} (hT : ValuedFiltration.IsOppositeFiltration T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, infinityProbeFiltration ⊞₂ Fs v = T) (baseAndLeftProfileMass distinguishedProfileMass N U e : ℝ)
    (hΦ : ∀ v ∈ V, radialNorm (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, radialNorm (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ conePairing (Φ v) (u v))
    {ξ η : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) (hη : η.HasFiniteFiltrationDegree) (hSourceWitnessNormSqLe : radialNorm ξ ^ 2 ≤ N + o₁) (hRateMulNNonneg : radialNorm η ^ 2 ≤ U + o₁)
    (hSourceInfinitySlopeLower : HI * distinguishedProfileMass - o ≤ CompletedFamilyFiltration.asymptoticJetPairing OnePoint.infty (HI • infinityProbeFiltration) ξ - ξ.degreeDefect)
    (hTargetInfinitySlopeLower : -o ≤ CompletedFamilyFiltration.asymptoticJetPairing OnePoint.infty (HI • infinityProbeFiltration) η - η.degreeDefect)
    (hSourceFiniteSlopeLower : ∀ v ∈ V, tripleWindowVariable * baseAndLeftProfileMass - o ≤ CompletedFamilyFiltration.asymptoticJetPairing v (tripleWindowVariable • Fs v) ξ)
    (hTargetFiniteSlopeLower : ∀ v ∈ V, tripleWindowVariable * U - o ≤ CompletedFamilyFiltration.asymptoticJetPairing v (tripleWindowVariable • Fs v) η)
    (hSourceSectionSlopeLower : ∀ v ∈ V, (δ * tripleWindowVariable : ℝ≥0) * N - o ≤ CompletedFamilyFiltration.asymptoticJetPairing v ((δ * tripleWindowVariable) • Φ v) ξ)
    (hPlacedSectionSlopeLower : ∀ v ∈ V, tripleWindowVariable * U - o ≤ CompletedFamilyFiltration.asymptoticJetPairing v (tripleWindowVariable • u v) η)
    (hSourceDualPairingLower : -HI * (baseAndLeftProfileMass + distinguishedProfileMass) - o ≤ HI * conePairing ξ (CompletedFamilyFiltration.constantLift _ T'))
    (hTargetDualPairingLower : -HI * U - o ≤ HI * conePairing η (CompletedFamilyFiltration.constantLift _ T')) :
    e ≤ conePairing ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * tripleWindowVariable) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < tripleWindowVariable := by simp_all
  have hH : (0 : ℝ) < HI := by simp_all
  have hd : (0 : ℝ) < δ := by simp_all
  have hDerivedBoundOrVanishing : (δ : ℝ) ≤ 1 := by simp_all
  set χ := ξ ⊞₂ δ • η with hChosenProfileEq
  have hχ := hChosenProfileEq ▸ hξ.box (hη.smul δ)
  let g v z := CompletedFamilyFiltration.asymptoticJetPairing v z ξ +
    δ * CompletedFamilyFiltration.asymptoticJetPairing v z η - CompletedFamilyFiltration.asymptoticJetPairing v z χ
  let probe v := if g v (tripleWindowVariable • Fs v) ≤ g v ((δ * tripleWindowVariable) • Φ v)
    then (δ * tripleWindowVariable) • Φ v else tripleWindowVariable • Fs v
  have hprobe v : g v (tripleWindowVariable • Fs v) ≤ g v (probe v) ∧
      g v ((δ * tripleWindowVariable) • Φ v) ≤ g v (probe v) := by
    dsimp only [probe]
    split <;> grind
  have hSideCondition : V.Nonempty := by simp_all
  obtain ⟨w, hw, hMinimizerCondition⟩ := V.exists_min_image (fun v ↦ g v (probe v)) hSideCondition
  have hqc : (V.card : ℝ) * g w (probe w) ≤ ∑ v ∈ V, g v (probe v) := by
    have := Finset.card_nsmul_le_sum V (fun v ↦ g v (probe v)) (g w (probe w)) hMinimizerCondition
    simp_all
  have hsum : ∑ v ∈ V, g v (probe v) = ∑ v ∈ V, CompletedFamilyFiltration.asymptoticJetPairing v (probe v) ξ + δ * ∑ v ∈ V, CompletedFamilyFiltration.asymptoticJetPairing v (probe v) η -
      ∑ v ∈ V, CompletedFamilyFiltration.asymptoticJetPairing v (probe v) χ := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := CompletedFamilyFiltration.objective_add_le_box (insert OnePoint.infty V) (Function.update probe OnePoint.infty (HI • infinityProbeFiltration)) hξ (hη.smul δ)
  rw [← hChosenProfileEq, CompletedFamilyFiltration.filtration_objective_smul] at hb
  simp only [sum_slopes_insert_update hV] at hb
  unfold CompletedFamilyFiltration.divisorDegree at hb
  have h1 := slope_sub_defect_le_fiber_pairing p OnePoint.infty w (HI • infinityProbeFiltration) hχ
  rw [cone_pairing_smul_right] at h1
  have hScaledTargetInfinitySlopeLower := mul_le_mul_of_nonneg_left hTargetInfinitySlopeLower hd.le
  have hG : ∑ v ∈ V, g v (probe v) ≤ HI * conePairing (χ.evaluationFiber w) infinityProbeFiltration - HI * distinguishedProfileMass + o + δ * o := by
    linarith
  have hA := pairing_sum_le_pairing_box (χ.evaluationFiber w) infinityProbeFiltration (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.pairing_opposite_add_nonpos (χ.evaluationFiber w)
  have hD := CompletedFamilyFiltration.inner_le_eval_inner χ (CompletedFamilyFiltration.constantLift _ T') w
  rw [CompletedFamilyFiltration.eval_const_filtration] at hD
  have hE := pairing_sum_le_pairing_box (CompletedFamilyFiltration.constantLift _ T') ξ (δ • η)
  rw [← hChosenProfileEq, cone_pairing_smul_right, cone_pairing_comm (CompletedFamilyFiltration.constantLift _ T') ξ, cone_pairing_comm (CompletedFamilyFiltration.constantLift _ T') η, cone_pairing_comm (CompletedFamilyFiltration.constantLift _ T') χ] at hE
  have hB := CompletedFamilyFiltration.slope_pairing_le_fiber_pairing χ w (tripleWindowVariable • Fs w)
  rw [cone_pairing_smul_left, cone_pairing_comm (Fs w)] at hB
  have hFirstComparisonBound := (hprobe w).1
  dsimp only [g] at hFirstComparisonBound
  have statusSide := mul_le_mul_of_nonneg_left (hTargetFiniteSlopeLower w hw) hd.le
  have hLinearCostLeWidth : tripleWindowVariable * baseAndLeftProfileMass - o + δ * (tripleWindowVariable * U - o) - g w (probe w) ≤ tripleWindowVariable * conePairing (χ.evaluationFiber w) (Fs w) := by
    grind
  have hCombinedUpperLe : conePairing (χ.evaluationFiber w) infinityProbeFiltration ≤ -conePairing ξ (CompletedFamilyFiltration.constantLift _ T') - δ * conePairing η (CompletedFamilyFiltration.constantLift _ T') - conePairing (χ.evaluationFiber w) (Fs w) := by
    linarith
  have firstCoordinate := mul_le_mul_of_nonneg_left hG hL.le
  have hResidueModulusGeTwo := mul_le_mul_of_nonneg_left hCombinedUpperLe (mul_pos hL hH).le
  have hUpperEstimate := mul_le_mul_of_nonneg_left hSourceDualPairingLower hL.le
  have fourVertexTensor := mul_le_mul_of_nonneg_left hTargetDualPairingLower (mul_pos hL hd).le
  have hSizeEstimate := mul_le_mul_of_nonneg_left hLinearCostLeWidth hH.le
  have hSelectedWitnessEq :=
    scalar_probe_gap_le_ten_error hL (by exact_mod_cast hq) hInfinityScaleLeHalfFiniteTotal hd.le hDerivedBoundOrVanishing ho hqc (by
    linarith)
  have hgt := (hprobe w).2
  dsimp only [g] at hgt
  have ha := hSourceSectionSlopeLower w hw
  push_cast at ha
  have hlip := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm η w (tripleWindowVariable • u w) ((δ * tripleWindowVariable) • Φ w)
  have hSecondComparisonInequality : dist (tripleWindowVariable • u w) ((δ * tripleWindowVariable) • Φ w) ^ 2 ≤ (tripleWindowVariable : ℝ) ^ 2 * U + ((δ : ℝ) * tripleWindowVariable) ^ 2 * N -
      2 * tripleWindowVariable * (δ * tripleWindowVariable) * e := by
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, radial_norm_smul, cone_pairing_smul_smul, mul_pow, mul_pow, hu w hw, hΦ w hw, cone_pairing_comm (u w)]
    push_cast
    have h0 : (0 : ℝ) ≤ tripleWindowVariable * (δ * tripleWindowVariable) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have hProbeDistanceNormSubSqNonneg := sq_nonneg (dist (tripleWindowVariable • u w) ((δ * tripleWindowVariable) • Φ w) - tripleWindowVariable * radialNorm η)
  have r1 := mul_le_mul_of_nonneg_left hlip hL.le
  have r2 := mul_le_mul_of_nonneg_left (hPlacedSectionSlopeLower w hw) hL.le
  have hComparisonAfterNonnegMul := mul_le_mul_of_nonneg_left hRateMulNNonneg (sq_nonneg (tripleWindowVariable : ℝ))
  have hMixedProbePairingLower : tripleWindowVariable * (δ * tripleWindowVariable) * e - (δ * tripleWindowVariable) ^ 2 * N / 2 - tripleWindowVariable * o - tripleWindowVariable ^ 2 * o₁ / 2 ≤
      (tripleWindowVariable : ℝ) * CompletedFamilyFiltration.asymptoticJetPairing w ((δ * tripleWindowVariable) • Φ w) η := by
    linarith
  have hcf := CompletedFamilyFiltration.slope_pairing_le_fiber_pairing χ w ((δ * tripleWindowVariable) • Φ w)
  rw [cone_pairing_smul_left] at hcf
  have hcs := (le_abs_self _).trans (abs_cone_pairing_le_mul_norm (Φ w) (χ.evaluationFiber w))
  rw [CompletedFamilyFiltration.norm_completed_filtration_eval] at hcs
  have hQ : radialNorm χ ^ 2 = radialNorm ξ ^ 2 + (δ : ℝ) ^ 2 * radialNorm η ^ 2 + 2 * δ * conePairing ξ η := by
    rw [hChosenProfileEq, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right]
    ring
  have hPositiveOrNonneg : (0 : ℝ) ≤ δ * tripleWindowVariable := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs hPositiveOrNonneg
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (radialNorm (Φ w)) (radialNorm χ)) hPositiveOrNonneg
  have hCombinedProbeSlopeUpper : CompletedFamilyFiltration.asymptoticJetPairing w ((δ * tripleWindowVariable) • Φ w) χ ≤
      δ * tripleWindowVariable * (N + (radialNorm ξ ^ 2 + δ ^ 2 * radialNorm η ^ 2 + 2 * δ * conePairing ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact pairing_le_of_scalar_probe_bounds hL hd hDerivedBoundOrVanishing ho ho₁ ha hMixedProbePairingLower hCombinedProbeSlopeUpper (by linarith) hSourceWitnessNormSqLe hRateMulNNonneg

theorem valuationFiltrationPairingSum (s : OnePoint K) (θ ε : ℝ≥0) (hParameterPositive : 0 < θ) (hParameterAtMostOne : θ < 1) (hε : 0 < ε) {m o localProfileTolerance}
    {z₀ y : M.F} {ζ : FrobeniusFamilyFiltration p M}
    (h1 : m / θ - o ≤ CompletedFamilyFiltration.asymptoticJetPairing s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * radialNorm y ^ 2 - o ≤ CompletedFamilyFiltration.asymptoticJetPairing s ((ε / (1 - θ)) • y) ζ)
    (h3 : conePairing z₀ y ≤ m) (h4 : dist (ζ.evaluationFiber s) y ≤ localProfileTolerance) :
    ε * radialNorm y ^ 2 - o - radialNorm z₀ * localProfileTolerance ≤ CompletedFamilyFiltration.asymptoticJetPairing s (z₀ ⊞₂ ε • y) ζ - CompletedFamilyFiltration.asymptoticJetPairing s z₀ ζ := by
  have hMixingParameterLtOne : (θ : ℝ) < 1 := by simp_all
  have hMixingParameterPosReal : (0 : ℝ) < θ := by simp_all
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub hParameterAtMostOne.le
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]
    exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]
    exact Real.toNNReal_coe
  have hGeomOrGeodesic : CompleteCAT0Space.geodesicInterpolate (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [geodesic_interpolate_eq_box _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ hParameterPositive.ne',
      mul_div_cancel₀ _ (by
    linarith), one_smul]
  have hcon := CompletedFamilyFiltration.slope_pairing_has_pairing_properties (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  rw [hGeomOrGeodesic] at hcon
  have hFiberCardOrComparison := CompletedFamilyFiltration.slope_pairing_le_fiber_pairing (ξ := ζ) (s := s) (z := z₀)
  have hlip := cone_pairing_sub_le_norm_mul_dist z₀ (ζ.evaluationFiber s) y
  have hNormMulFiberDistanceLe :=
    mul_le_mul_of_nonneg_left h4 (radial_norm_nonneg z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    simp_all
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * radialNorm y ^ 2 - o) = ε * radialNorm y ^ 2 - (1 - θ) * o := by
    grind
  have hIntersectionComparison := mul_le_mul_of_nonneg_left h1 hMixingParameterPosReal.le
  have hComplementaryIdentity := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  linarith

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β'} {z₀ n' y y' : M.F} {ζ ω : FrobeniusFamilyFiltration p M}
    (hPreservedCondition : ValuedFiltration.IsOppositeFiltration z₀ n') (hk : ValuedFiltration.IsSplitAlongFiltration z₀ n' y)
    (hPairingComparison : ε * radialNorm y ^ 2 - g ≤ CompletedFamilyFiltration.asymptoticJetPairing s (z₀ ⊞₂ ε • y) ζ - CompletedFamilyFiltration.asymptoticJetPairing s z₀ ζ)
    (hζ : radialNorm ζ ^ 2 ≤ radialNorm y ^ 2 + o₁) (hω : ω.HasFiniteFiltrationDegree) (hβ : β ≤ CompletedFamilyFiltration.asymptoticJetPairing s z₀ ω - ω.degreeDefect)
    (hFiberCardOrComparison : dist (ω.evaluationFiber w) y' ≤ o₂) (hβ' : -β' ≤ conePairing y' n') :
    ε * conePairing ζ ω ≤ ε * conePairing y' y + β' - β + o₂ * (radialNorm z₀ + ε * radialNorm y) +
      radialNorm ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  set z₁ := z₀ ⊞₂ ε • y with hz₁
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * radialNorm y := by rw [hz₁, dist_left_box_eq_radial_norm, radial_norm_smul]
  have hPairingEstimate := CompletedFamilyFiltration.pairing_sub_ge_inner_sub_error (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [CompletedFamilyFiltration.completed_filtration_pairing_smul, CompletedFamilyFiltration.completed_filtration_pairing_smul, radial_norm_smul, cone_pairing_smul_left, hdist] at hPairingEstimate
  have hsq : (ε * radialNorm y) ^ 2 + (ε * radialNorm ζ) ^ 2 - 2 * (ε * CompletedFamilyFiltration.asymptoticJetPairing s z₁ ζ - ε * CompletedFamilyFiltration.asymptoticJetPairing s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    nlinarith
  have hScaleIdentity := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (radial_norm_nonneg ω)
  have transportSlotNode := slope_sub_defect_le_fiber_pairing p s w z₁ hω
  have ho₂ := dist_nonneg.trans hFiberCardOrComparison
  have hfy : conePairing (ω.evaluationFiber w) z₁ - conePairing y' z₁ ≤ radialNorm z₁ * o₂ := by
    have h := cone_pairing_sub_le_norm_mul_dist z₁ (ω.evaluationFiber w) y'
    rw [cone_pairing_comm z₁, cone_pairing_comm z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hFiberCardOrComparison (radial_norm_nonneg _))
  have hnz : radialNorm z₁ ≤ radialNorm z₀ + ε * radialNorm y := by
    simpa [radialNorm, dist_comm z₁ z₀, hdist, add_comm] using dist_triangle z₁ z₀ (0 : M.F)
  have hfo := mul_le_mul_of_nonneg_right hnz ho₂
  have branchPlace : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, cone_box_comm z₀, ValuedFiltration.IsOppositeFiltration.box_box_opposite_cancel hPreservedCondition (ValuedFiltration.IsOppositeFiltration.is_split_along_smul hPreservedCondition hk ε)]
  have hConvolutionClosed := pairing_sum_le_pairing_box y' z₁ n'
  rw [branchPlace, cone_pairing_smul_right] at hConvolutionClosed
  linarith

theorem frobenius_up_add_apply a b s :
    (IsAdmissibleReindexing.frobeniusAction K p).up (a + b) s = (IsAdmissibleReindexing.frobeniusAction K p).up a ((IsAdmissibleReindexing.frobeniusAction K p).up b s) := by
  unfold IsAdmissibleReindexing.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem forward_point_twist_zero s : (IsAdmissibleReindexing.frobeniusAction K p).up 0 s = s := by
  simp [IsAdmissibleReindexing.up]

variable (j : ℕ)

theorem frobenius_iterate_section_formula (ξ : FrobeniusFamilyFiltration p M) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ).extendedFiltrationDegree = ((IsAdmissibleReindexing.frobeniusAction K p).q : ENNReal) ^ j * ξ.extendedFiltrationDegree := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (CompletedFamilyFiltration.forward_twist_filtration_invariants ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

end ShuktaAnalysis.Field.FrobeniusPairingEstimates

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IteratedFrobeniusPullback

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.FrobeniusPairingEstimates

variable {P : Nat.Primes} {M : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (j : ℕ)

theorem has_finite_degree {ξ} (hξ : ξ.HasFiniteFiltrationDegree) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).HasFiniteFiltrationDegree := by
  have h := frobenius_iterate_section_formula (p := (P : ℕ)) j ξ
  exact h.trans_ne (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ)

theorem evaluationFiber ξ s :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).evaluationFiber s = ξ.evaluationFiber ((primeClosureFrobeniusAction P).up j s) := by
  induction j generalizing ξ with
  | zero => simp [IsAdmissibleReindexing.up]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, CompletedFamilyFiltration.eval_forward_twist_filtration, add_comm j 1]
    exact congrArg ξ.evaluationFiber (frobenius_up_add_apply (p := (P : ℕ)) 1 j s).symm

theorem realization_norm_eq ξ : radialNorm ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) = radialNorm ξ := by
  rw [← CompletedFamilyFiltration.norm_completed_filtration_eval _ OnePoint.infty, evaluationFiber,
    CompletedFamilyFiltration.norm_completed_filtration_eval]

/-- Relates the cone pairing after iterated Frobenius to the original realization pairing. -/
theorem cone_pairing_iterate_frobenius ξ (y : M.F) :
    conePairing ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) y) = conePairing ξ (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (CompletedFamilyFiltration.forward_twist_filtration_invariants _ (CompletedFamilyFiltration.constantLift
      (primeClosureFrobeniusAction P) y) OnePoint.infty 0).1.trans ih

theorem level_pairing_eq_scaled_value ξ s (z : M.F) (r : ℝ≥0) :
    CompletedFamilyFiltration.asymptoticJetPairing s (r • z) ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * CompletedFamilyFiltration.asymptoticJetPairing ((primeClosureFrobeniusAction P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  let Λ := primeClosureFrobeniusAction P
  let F := CompletedFamilyFiltration.frobeniusAction (Λ := Λ) (M := M)
  simp only [Nat.cast_pow]
  change CompletedFamilyFiltration.asymptoticJetPairing s (r • z) (F^[j] ξ) =
    (P : ℝ) ^ j * CompletedFamilyFiltration.asymptoticJetPairing (Λ.up j s)
      ((r / ((P : ℕ) : ℝ≥0) ^ j) • z) ξ
  induction j generalizing s r with
  | zero => simp [IsAdmissibleReindexing.up]
  | succ j ih =>
    have hp : ((P : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast P.2.ne_zero
    have hs := (CompletedFamilyFiltration.forward_twist_filtration_invariants
      (F^[j] ξ) ξ s ((r / (P : ℕ)) • z)).2.2
    rw [show Λ.q = (P : ℕ) from rfl, smul_smul, mul_div_cancel₀ _ hp] at hs
    have hup : Λ.up (j + 1) s = Λ.up j (Λ.up 1 s) :=
      frobenius_up_add_apply (p := (P : ℕ)) j 1 s
    rw [Function.iterate_succ_apply', hs, ih, div_div, hup]
    simp only [pow_succ, mul_left_comm, mul_comm, mul_assoc]

theorem forward_point_twist_zero : (primeClosureFrobeniusAction P).up j ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
  simp [IsAdmissibleReindexing.up]

/-- Computes the image of a point under the iterated Frobenius map. -/
theorem frobenius_up_point_eq (a : primeFieldAlgClosure P) :
    (primeClosureFrobeniusAction P).up j (a : OnePoint (primeFieldAlgClosure P)) = ((a ^ ((P : ℕ) ^ j) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
  simp [IsAdmissibleReindexing.up, primeClosureFrobeniusAction]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    rfl

theorem frobenius_up_infty : (primeClosureFrobeniusAction P).up j (OnePoint.infty : OnePoint (primeFieldAlgClosure P)) = OnePoint.infty := rfl

theorem degree_eq_iSup_approximation_degree {ξ} (hξ : ξ.HasFiniteFiltrationDegree) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).degreeDefect = (P : ℝ) ^ j * ξ.degreeDefect := by
  have h := congrArg ENNReal.toReal (frobenius_iterate_section_formula (p := (P : ℕ)) j ξ)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
  exact h

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IteratedFrobeniusPullback
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

namespace ThirtiethPowerBounds

theorem hundred_le_scale {comparisonBase : ℝ} (hT : 100 ≤ comparisonBase) : 100 ≤ comparisonBase ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem zpow_le_div_hundred_of_succ_le {comparisonBase : ℝ} (hT : 100 ≤ comparisonBase) {a b : ℤ} (hab : a + 1 ≤ b) : comparisonBase ^ a ≤ comparisonBase ^ b / 100 := by
  have h0 : 0 < comparisonBase := by linarith
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ ≤ comparisonBase ^ a * comparisonBase := by gcongr
    _ = comparisonBase ^ (a + 1) := by rw [zpow_add₀ h0.ne', zpow_one]
    _ ≤ _ := zpow_le_zpow_right₀ (by linarith) hab

theorem zpow_thirtieth_power (comparisonBase : ℝ) (n : ℤ) : (comparisonBase ^ 30) ^ n = comparisonBase ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

/-- Bounds the rescaled norm error by the inverse 200th power of the original scale. -/
theorem add_one_mul_pow30_neg8_le_zpow_neg200 {comparisonBase x : ℝ} (hT : 100 ≤ comparisonBase) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ comparisonBase ^ 6) :
    (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) ≤ comparisonBase ^ (-200 : ℤ) := by
  have hp : 0 < comparisonBase := by linarith
  have h3 := le_of_sq_le_sq (by simpa [← pow_mul] using hx) (by positivity : 0 ≤ comparisonBase ^ 3)
  have h4 : x + 1 ≤ comparisonBase ^ (4 : ℕ) := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ comparisonBase) (n := 3)]
  rw [zpow_thirtieth_power]
  calc
    _ ≤ comparisonBase ^ (4 : ℤ) * comparisonBase ^ (30 * -8 : ℤ) := by rw [zpow_ofNat]; gcongr
    _ = comparisonBase ^ (-236 : ℤ) := by rw [← zpow_add₀ hp.ne']; norm_num
    _ ≤ _ := zpow_le_zpow_right₀ (by linarith) (by decide)

/-- The slope error at the thirtieth power scale satisfies the required inverse power estimate. -/
theorem slope_error_pow30_le_beta_zpow_neg140 {comparisonBase β : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 0 ≤ β) :
    20 * β * (comparisonBase ^ 30) ^ (-20 : ℤ) ≤ β * comparisonBase ^ (-140 : ℤ) := by
  rw [zpow_thirtieth_power]
  change 20 * β * comparisonBase ^ (-600 : ℤ) ≤ _
  have h := zpow_le_div_hundred_of_succ_le hT (a := -600) (b := -140) (by decide)
  have hp : 0 ≤ comparisonBase ^ (-140 : ℤ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hβ, mul_nonneg hβ hp]

/-- Bounds the weighted norm error at the thirtieth power scale by beta times the inverse 140th power. -/
theorem mul_add_one_decay_le_beta_zpow_neg140 {comparisonBase β t x : ℝ} (hT : 100 ≤ comparisonBase) (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ comparisonBase ^ 6) : t * (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) ≤ β * comparisonBase ^ (-140 : ℤ) := by
  rw [mul_assoc]
  calc
    _ ≤ β * comparisonBase ^ (-200 : ℤ) := mul_le_mul ht (add_one_mul_pow30_neg8_le_zpow_neg200 hT hx0 hx) (by positivity) (hPositiveOrNonneg.trans ht)
    _ ≤ _ := by gcongr <;> first | linarith | decide

theorem zpow_neg40_mul_lo_le_beta {comparisonBase β tripleWindowVariable : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 0 ≤ β) (hFiniteProbeScaleSign : 0 ≤ tripleWindowVariable)
    (hLocalRealizationWitness : tripleWindowVariable ≤ β * comparisonBase ^ 2) : comparisonBase ^ (-40 : ℤ) * tripleWindowVariable ≤ β := by
  calc
    _ ≤ comparisonBase ^ (-40 : ℤ) * (β * comparisonBase ^ (2 : ℕ)) := by gcongr
    _ = β * comparisonBase ^ (-38 : ℤ) := by
      rw [mul_left_comm, ← zpow_ofNat, ← zpow_add₀ (by positivity : 0 < comparisonBase).ne']
      norm_num
    _ ≤ _ := mul_le_of_le_one_right hβ (zpow_le_one_of_nonpos₀ (by linarith) (by decide))

theorem log_one_add_le_sq_of_le_pow62 {T h} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hTargetNonzero : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      nlinarith
    have : 1 ≤ T ^ 62 := by bound
    linarith
  have h2 := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos hTargetNonzero
  push_cast at h2
  nlinarith

end ThirtiethPowerBounds
namespace FrobeniusSwapErrors

private theorem frobenius_residual_bounds {T β A k R : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β)
    (hβA : β ≤ A) (hA : 0 < A) (hk : 0 ≤ k)
    (hR : R = k * A * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) :
    R / (k * A) ≤ 4 * β * T ^ (-6 : ℤ) ∧ β * R / (k * A ^ 2) ≤ 4 * β * T ^ (-6 : ℤ) ∧
      4 * T ^ (-9 : ℤ) + √(2 * R / k) / A ≤ 7 * T ^ (-3 : ℤ) := by
  have h0 : 0 < T := by linarith
  have hs : 10 ≤ √T := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith)
  have hr : √T / T ≤ 1 / 10 := by
    rw [div_le_iff₀ h0]
    nlinarith [Real.sq_sqrt h0.le]
  have hd : T ^ 2 * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)) ≤ 4 * T ^ (-6 : ℤ) := by
    rw [show T ^ 2 * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)) =
      (24 * (√T / T) + 1) * T ^ (-6 : ℤ) by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ k * A * β by positivity)
  rw [← show R = k * A * β * (T ^ 2 * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) by rw [hR]; ring] at h
  refine ⟨div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith only [h]), ?_, ?_⟩
  · refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    nlinarith only [mul_le_mul_of_nonneg_left h hβ,
      mul_le_mul_of_nonneg_left hβA (show 0 ≤ 4 * β * T ^ (-6 : ℤ) * k * A by positivity)]
  · have hx : 2 * R / k ≤ (3 * A * T ^ (-3 : ℤ)) ^ 2 := by
      refine div_le_of_le_mul₀ hk (by positivity) ?_
      rw [show (3 * A * T ^ (-3 : ℤ)) ^ 2 = 9 * A ^ 2 * T ^ (-6 : ℤ) by field_simp; ring]
      nlinarith only [h, mul_le_mul_of_nonneg_left hβA (show 0 ≤ 8 * k * A * T ^ (-6 : ℤ) by positivity),
        show 0 ≤ k * A ^ 2 * T ^ (-6 : ℤ) by positivity]
    have he : √(2 * R / k) / A ≤ 3 * T ^ (-3 : ℤ) := by
      refine div_le_of_le_mul₀ hA.le (by positivity) ?_
      simpa [mul_right_comm] using (Real.sqrt_le_left (by positivity)).mpr hx
    linarith [zpow_le_zpow_right₀ (show 1 ≤ T by linarith) (show (-9 : ℤ) ≤ -3 by decide)]

/-- The Frobenius square root error is bounded by nine times the inverse cube of T. -/
theorem frobenius_sqrt_error_le_nine_zpow {T β MatchesOrbitActivity k} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hWitnessEstimate : β ≤ MatchesOrbitActivity) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * MatchesOrbitActivity * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / MatchesOrbitActivity ≤
      9 * T ^ (-3 : ℤ) := by
  have h := (frobenius_residual_bounds hT (by linarith : 0 ≤ β) hWitnessEstimate
    (by linarith) hk.le rfl).2.2
  linarith [show 0 ≤ T ^ (-3 : ℤ) by positivity]

/-- The combined Frobenius swap errors are bounded by epsilon times the inverse thirty-first power of the base scale. -/
theorem frobenius_swap_error_le_eps_zpow {integerWindowGridPoint T β ε t nz baseSectionNormSq partnerNorm o₂ realizationError scaledLowerSlope Q slopeErrorTerm o₁ g : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * integerWindowGridPoint) ≤ ε) (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ β * integerWindowGridPoint ^ 3) (hNormNonneg : 0 ≤ nz) (hz : nz ≤ β * integerWindowGridPoint ^ 4)
    (hDerivedQuantityNonneg : 0 ≤ baseSectionNormSq) (hΦ : baseSectionNormSq ≤ integerWindowGridPoint ^ 3) (hPartnerWeightNonneg : 0 ≤ partnerNorm) (hω : partnerNorm ≤ 2 * integerWindowGridPoint ^ 3) (hSecondErrorNonneg : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (hApproxErrorNonneg : 0 ≤ realizationError) (hRealizationErrorLeInvPowFive : realizationError ≤ integerWindowGridPoint ^ (-145 : ℤ)) (hWeightNonnegative : 0 ≤ Q) (hQ : Q ≤ 3 * integerWindowGridPoint ^ 3)
    (hPositiveLimitOrScale : 0 ≤ scaledLowerSlope) (hl : scaledLowerSlope ≤ 3 * β * integerWindowGridPoint ^ 3) (hPairingErrorIdentity : slopeErrorTerm = 20 * β * T ^ (-20 : ℤ)) (hFirstErrorNonneg : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (baseSectionNormSq + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ scaledLowerSlope * realizationError + Q * (20 * β * T ^ (-20 : ℤ)) + β * (baseSectionNormSq + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * realizationError - -slopeErrorTerm + o₂ * (nz + ε * baseSectionNormSq) + partnerNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * integerWindowGridPoint ^ (-31 : ℤ) := by
  subst hCorrespondenceTransfer hPairingErrorIdentity
  have hTargetNonzero : 0 < integerWindowGridPoint := by linarith
  have hStrictNondegeneracy : 0 ≤ β := by linarith
  have hε0 := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have hBetaLeTwiceEpsScale := (div_le_iff₀ (by positivity)).mp hε
  set x := integerWindowGridPoint⁻¹ with hx
  have hx0 := inv_pos.mpr hTargetNonzero
  have hBoxShiftInvariance := mul_inv_cancel₀ hTargetNonzero.ne'
  have hxp := fun n ↦ pow_nonneg hx0.le n
  have hScaleCompareLongRatio := fun n ↦ pow_nonneg hTargetNonzero.le n
  have red (k m : ℕ) : integerWindowGridPoint ^ k * x ^ (k + m) = x ^ m := by
    rw [pow_add, ← mul_assoc, ← mul_pow, hBoxShiftInvariance, one_pow, one_mul]
  have gap (a b : ℕ) (hab : a < b) : x ^ b ≤ x ^ a / 100 := by
    simpa only [zpow_neg, zpow_natCast, ← inv_pow, ← hx] using
      ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hT (a := -(b : ℤ)) (b := -(a : ℤ)) (by omega)
  simp only [zpow_neg, zpow_ofNat, ← pow_mul, ← inv_pow, Nat.reduceMul, ← hx]
    at ho₂ ho₁ hg hRealizationErrorLeInvPowFive ⊢
  have hSummationOrLowerBound : 1 ≤ integerWindowGridPoint ^ 3 := one_le_pow₀ (by linarith)
  have hPhiAddOneLeTwiceCube : baseSectionNormSq + 1 ≤ 2 * integerWindowGridPoint ^ 3 := by linarith
  have hA :=
    calc t * realizationError ≤ (β * integerWindowGridPoint ^ 3) * x ^ 145 := mul_le_mul ht hRealizationErrorLeInvPowFive hApproxErrorNonneg (mul_nonneg hStrictNondegeneracy (hScaleCompareLongRatio 3))
      _ ≤ (ε * (2 * integerWindowGridPoint) * integerWindowGridPoint ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (hScaleCompareLongRatio 3)) (hxp 145)
      _ = 2 * ε * x ^ 141 := by grind
  have hB :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * integerWindowGridPoint)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * x ^ 599 := by grind
  have hnz := hz.trans (mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (hScaleCompareLongRatio 4))
  have hEpsPhiLeEpsCube := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC :=
    calc o₂ * (nz + ε * baseSectionNormSq) ≤ (9 * x ^ 90) * (ε * (2 * integerWindowGridPoint) * integerWindowGridPoint ^ 4 + ε * integerWindowGridPoint ^ 3) :=
        by bound
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by grind
  have g1 :=
    calc scaledLowerSlope * realizationError ≤ (3 * β * integerWindowGridPoint ^ 3) * x ^ 145 :=
        mul_le_mul hl hRealizationErrorLeInvPowFive hApproxErrorNonneg (mul_nonneg (mul_nonneg (by norm_num) hStrictNondegeneracy) (hScaleCompareLongRatio 3))
      _ = 3 * β * x ^ 142 := by grind
  have g2 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * integerWindowGridPoint ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) hStrictNondegeneracy) (hxp 600))
      _ = 60 * β * x ^ 597 := by grind
  have hFiberwiseKeyValidity :=
    calc β * (baseSectionNormSq + 1) * x ^ 240 ≤ β * (2 * integerWindowGridPoint ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhiAddOneLeTwiceCube hStrictNondegeneracy) (hxp 240)
      _ = 2 * β * x ^ 237 := by grind
  have hSpecializedComparison :=
    calc nz * (4 * x ^ 270) ≤ (β * integerWindowGridPoint ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * x ^ 266 := by grind
  have hgb : g ≤ 4 * β * x ^ 142 := by
    linarith [mul_le_mul_of_nonneg_left (gap 142 597 (by decide)) hStrictNondegeneracy,
      mul_le_mul_of_nonneg_left (gap 142 237 (by decide)) hStrictNondegeneracy,
      mul_le_mul_of_nonneg_left (gap 142 266 (by decide)) hStrictNondegeneracy]
  have hFirstErrorLeTwiceInvPow237 :=
    ho₁.trans (calc (baseSectionNormSq + 1) * x ^ 240 ≤ (2 * integerWindowGridPoint ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right hPhiAddOneLeTwiceCube (hxp 240)
      _ = 2 * x ^ 237 := by grind)
  have hScaleMulInvPow142 : integerWindowGridPoint * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have firstCoordinate := mul_le_mul_of_nonneg_left hFirstErrorLeTwiceInvPow237 (sq_nonneg ε)
  have hResidueModulusGeTwo : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have hUpperEstimate :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (hxp 142)) hε0.le
  have fourVertexTensor : ε * (ε * (2 * integerWindowGridPoint) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← hScaleMulInvPow142]
                                                                                                       ring
  have hSizeEstimate := mul_le_mul_of_nonneg_left (gap 140 237 (by decide)) (sq_nonneg ε)
  have hFourVertexResidualBound := mul_le_mul_of_nonneg_left (gap 140 141 (by decide)) (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have hEpsSqMulInvPow140Nonneg := mul_nonneg (sq_nonneg ε) (hxp 140)
  have hTorsionOrPointwiseSum : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    linarith
  have hSqrtErrorPerTerm :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt hTorsionOrPointwiseSum
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD :=
    calc partnerNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * integerWindowGridPoint ^ 3) * (5 * ε * x ^ 70) :=
        by bound
      _ = 10 * ε * x ^ 67 := by grind
  have decay (n : ℕ) (hn : 31 < n) := mul_le_mul_of_nonneg_left (gap 31 n hn) hε0.le
  linarith only [hA, hB, hC, hD, decay 141 (by decide), decay 599 (by decide), decay 85 (by decide),
    decay 87 (by decide), decay 67 (by decide), mul_nonneg hε0.le (hxp 31)]


end FrobeniusSwapErrors
namespace RescaledSlopeBounds


/-- Multiplying the slope error by a factor at most T preserves the required inverse power bound. -/
theorem mul_slope_error_le_beta_zpow_neg140 {integerWindowGridPoint T β Q : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 0 < β) (hWeightNonnegative : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * integerWindowGridPoint ^ (-140 : ℤ) := by
  subst T
  rw [ThirtiethPowerBounds.zpow_thirtieth_power]
  change Q * (20 * β * integerWindowGridPoint ^ (-600 : ℤ)) ≤ _
  have h : 20 * integerWindowGridPoint ^ (-570 : ℤ) ≤ integerWindowGridPoint ^ (-140 : ℤ) := by
    have := ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hT (a := -570) (b := -140) (by norm_num)
    linarith [show 0 ≤ integerWindowGridPoint ^ (-140 : ℤ) by positivity]
  calc
    _ ≤ integerWindowGridPoint ^ (30 : ℕ) * (20 * β * integerWindowGridPoint ^ (-600 : ℤ)) := by gcongr
    _ = β * (20 * integerWindowGridPoint ^ (-570 : ℤ)) := by
      rw [← zpow_ofNat]
      rw [show integerWindowGridPoint ^ (30 : ℤ) * (20 * β * integerWindowGridPoint ^ (-600 : ℤ)) =
        β * (20 * (integerWindowGridPoint ^ (30 : ℤ) * integerWindowGridPoint ^ (-600 : ℤ))) by ring,
        ← zpow_add₀ (by positivity : 0 < integerWindowGridPoint).ne']
      norm_num
    _ ≤ _ := by gcongr

/-- The norm error at the enlarged scale decays at least as the inverse 200th power of the base scale. -/
theorem add_one_mul_T_neg8_le_scale_neg200 {integerWindowGridPoint T x : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ integerWindowGridPoint ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ integerWindowGridPoint ^ (-200 : ℤ) := by
  subst T
  exact ThirtiethPowerBounds.add_one_mul_pow30_neg8_le_zpow_neg200 hT hx0 hx

/-- The scaled lower slope times the approximation error is bounded by beta times the inverse 140th power. -/
theorem scaled_lo_mul_error_le_beta_zpow {integerWindowGridPoint T β tripleWindowVariable x : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 0 < β) (hFiniteProbeScaleSign : 0 ≤ tripleWindowVariable)
    (hLocalRealizationWitness : tripleWindowVariable ≤ β * integerWindowGridPoint ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ integerWindowGridPoint ^ 6) :
    integerWindowGridPoint ^ (-40 : ℤ) * tripleWindowVariable * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * integerWindowGridPoint ^ (-140 : ℤ) := by
  subst T
  rw [← mul_assoc]
  exact ThirtiethPowerBounds.mul_add_one_decay_le_beta_zpow_neg140 hT (by positivity)
    (ThirtiethPowerBounds.zpow_neg40_mul_lo_le_beta hT hβ.le hFiniteProbeScaleSign hLocalRealizationWitness) hx0 hx

theorem log_one_add_le_sq_of_pow62 {T h} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := ThirtiethPowerBounds.log_one_add_le_sq_of_le_pow62 hT h0 hh

end RescaledSlopeBounds
namespace EqualTwistSwapErrors

set_option maxHeartbeats 800000 in
/-- The combined error in the equal twist pairing estimate is bounded by epsilon times the inverse thirty-first power. -/
theorem same_twist_swap_error_le_eps_zpow {comparisonBase T β MatchesOrbitActivity k ε t lo realizationError ny hPartitionComparison partnerNorm Or} (hT : 100 ≤ comparisonBase) (hScaleErrorComparison : T = comparisonBase ^ 30)
    (hβ : 0 < β) (hWitnessEstimate : β ≤ MatchesOrbitActivity) (hk : 0 ≤ k)
    (hOr : Or = k * MatchesOrbitActivity * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * comparisonBase) ≤ ε) (hErrorUpper : ε ≤ β) (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ β * comparisonBase ^ 3) (hPositiveMultiplicity : 0 ≤ lo)
    (hlo : lo ≤ β * comparisonBase ^ 3) (hApproxErrorNonneg : 0 ≤ realizationError) (hRealizationErrorLeInvPowFive : realizationError ≤ comparisonBase ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ comparisonBase ^ 6) (hF0 : 0 ≤ hPartitionComparison) (hF : hPartitionComparison ^ 2 ≤ comparisonBase) (hPartnerWeightNonneg : 0 ≤ partnerNorm) (hω : partnerNorm ^ 2 ≤ comparisonBase ^ 6 + 1) :
    t * realizationError + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * hPartitionComparison + ε * ny) +
      partnerNorm * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * MatchesOrbitActivity) + lo * realizationError +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * MatchesOrbitActivity ^ 2) + t * hPartitionComparison * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / MatchesOrbitActivity))) ≤
      ε * comparisonBase ^ (-31 : ℤ) := by
  have hu : 0 < comparisonBase := by linarith
  have hA : 0 < MatchesOrbitActivity := lt_of_lt_of_le hβ hWitnessEstimate
  have hT' : 100 ≤ T := hScaleErrorComparison ▸ ThirtiethPowerBounds.hundred_le_scale hT
  obtain ⟨hConstantInputLowerScaleLimit, hCombinedLookupBound, hDerivedScaleBound⟩ :=
    FrobeniusSwapErrors.frobenius_residual_bounds hT' hβ.le hWitnessEstimate hA hk hOr
  subst T
  have hε0 := lt_of_lt_of_le (by positivity) hε
  set v := comparisonBase⁻¹ with hv
  have hComponentIdentity := inv_pos.mpr hu
  have hv1 : v ≤ 1 / 100 := by simpa only [one_div] using inv_anti₀ (by norm_num) hT
  have r (m n : ℕ) : comparisonBase ^ m * v ^ (m + n) = v ^ n := by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu.ne', one_pow, one_mul]
  have hMultiplicativeComparison (m n : ℕ) (h : m ≤ n) : v ^ n ≤ v ^ m :=
    pow_le_pow_of_le_one hComponentIdentity.le (by linarith) h
  simp only [zpow_neg, zpow_ofNat, ← pow_mul, ← inv_pow, Nat.reduceMul, ← hv]
    at hConstantInputLowerScaleLimit hCombinedLookupBound hDerivedScaleBound hRealizationErrorLeInvPowFive ⊢
  have h1 : 1 ≤ comparisonBase ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ comparisonBase ^ 3 := le_of_sq_le_sq (by simpa [← pow_mul] using hy) (by positivity)
  have hLineNormSq : hPartitionComparison ≤ comparisonBase := by
    nlinarith
  have hPartnerNormLeTwiceCube : partnerNorm ≤ 2 * comparisonBase ^ 3 :=
    le_of_sq_le_sq (by nlinarith) (by positivity)
  have hNormYAddOneLeTwiceCube : ny + 1 ≤ 2 * comparisonBase ^ 3 := by linarith
  have hBetaLeTwiceEpsScale : β ≤ 2 * ε * comparisonBase := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * comparisonBase)).mp hε
    linarith
  have ht' {a : ℝ} (ha : a ≤ β * comparisonBase ^ 3) : a ≤ 2 * ε * comparisonBase ^ 4 := by
    rw [pow_succ]
    nlinarith only [ha, mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (by positivity : 0 ≤ comparisonBase ^ 3)]
  have hCancelScalar {a : ℝ} (ha : a ≤ β * comparisonBase ^ 3) : a * realizationError ≤ 2 * ε * v ^ 85 := by
    calc
      _ ≤ (2 * ε * comparisonBase ^ 4) * v ^ 145 :=
        mul_le_mul (ht' ha) hRealizationErrorLeInvPowFive hApproxErrorNonneg (by positivity)
      _ = 2 * ε * v ^ 141 := by linear_combination (2 * ε) * r 4 141
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 141 (by decide)) (by positivity)
  have hβ180 : 4 * β * v ^ 180 ≤ 50 * ε * v ^ 85 := by
    calc
      _ ≤ 4 * (2 * ε * comparisonBase) * v ^ 180 := by gcongr
      _ = 8 * ε * v ^ 179 := by linear_combination (8 * ε) * r 1 179
      _ ≤ _ := mul_le_mul (by linarith) (hMultiplicativeComparison 85 179 (by decide)) (by positivity) (by positivity)
  have hSecondWitness := hConstantInputLowerScaleLimit.trans hβ180
  have hRegroupedProduct := hCombinedLookupBound.trans hβ180
  have hExpLogEquality : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * comparisonBase) * v ^ 600 := by gcongr
      _ = 40 * ε * (comparisonBase ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 599 (by norm_num)) (by linarith)
  have hDualPairEq : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * comparisonBase) * (2 * comparisonBase ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (comparisonBase ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 236 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity ≤ 12 * v ^ 90 := by
    linarith [show 0 ≤ v ^ 90 by positivity]
  have hLO := hCancelScalar hlo
  have htUpper := ht' ht
  have hMeasurableRepresentativeAeEq : t * hPartitionComparison * (4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity) ≤ 24 * ε * v ^ 85 := by
    calc t * hPartitionComparison * (4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity) ≤ (2 * ε * comparisonBase ^ 4) * comparisonBase * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (comparisonBase ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * comparisonBase ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (comparisonBase ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 237 (by norm_num)) (by positivity)
  set G := 20 * β * v ^ 600 + Or / (k * MatchesOrbitActivity) + lo * realizationError +
    β * (ny + 1) * v ^ 240 + β * Or / (k * MatchesOrbitActivity ^ 2) +
    t * hPartitionComparison * (4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity)
  have hI : G ≤ 170 * ε * v ^ 85 := by
    dsimp only [G]
    linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 2 * ε)
  have hCubed : v ^ 3 ≤ 1 / 1000000 := by
    calc
      v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hComponentIdentity.le hv1 3
      _ = 1 / 1000000 := by norm_num
  set S := ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * G
  have hs : √S ≤ ε * v ^ 41 := by
    rw [Real.sqrt_le_left (by positivity)]
    dsimp only [S]
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hWeightedSwapSqrtLe : partnerNorm * √S ≤ 2 * ε * v ^ 38 := by
    calc
      _ ≤ (2 * comparisonBase ^ 3) * (ε * v ^ 41) := by gcongr
      _ = _ := by linear_combination (2 * ε) * r 3 38
  have S1 := hCancelScalar ht
  have hLinearNormErrorLe : 4 * v ^ 270 * (t * hPartitionComparison + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : comparisonBase ^ 3 ≤ comparisonBase ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * hPartitionComparison + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * comparisonBase ^ 4) * comparisonBase + ε * comparisonBase ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (comparisonBase ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 265 (by norm_num)) (by linarith)
  have hInvPow85LeInvPow38 := hMultiplicativeComparison 38 85 (by norm_num)
  have h38 : v ^ 38 ≤ v ^ 31 / 100 := by
    simpa only [zpow_neg, zpow_ofNat, ← inv_pow, ← hv] using
      ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hT (a := -38) (b := -31) (by decide)
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by linarith [pow_nonneg hComponentIdentity.le 31]
  have := mul_le_mul_of_nonneg_left hInvPow85LeInvPow38 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end EqualTwistSwapErrors

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open MeasureTheory
open scoped NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The enlarged scale preserves the underlying grid data and satisfies the prescribed power, error and capacity inequalities. -/
def IsPowerScaleExtension (w : ShuktaAnalyticData L) (c₁ k : ℕ) (sc : DigitApproximationScales) g sc' :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.HasAccurateFieldWindow c₁ sc' g

structure ReplicatedDigitPairingData (w : ShuktaAnalyticData L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (componentModulus : κ → ℕ)
    [∀ α, NeZero (componentModulus α)] (commonModulus : ℕ) [NeZero commonModulus] where
  sc : DigitApproximationScales
  sc₁ : DigitApproximationScales
  g : IsScaledIntegral
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  scale_capacity_bound : w.HasAccurateFieldWindow c sc g
  inv_scale_le_eta : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : LiftedFiltration L
  lifted_base_prime_eq : p₀.1.P = q₀
  base_prime_completely_split : (q₀ : ℕ) ∈ completelySplitPrimeSet L
  base_prime_le_T : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  rankProfile : κ → EquivariantLimitData g Lp
  iA : κ → ℕ
  tileEnd : κ → ℕ
  constraint_height_mono : g.K ≤ 2 * Lp
  exp_width_le_prime_mul_gap : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K
  profile_eq_one_on_tile : ∀ α i, iA α ≤ i → i < tileEnd α → (rankProfile α).rankProfile i = 1
  profile_eq_zero_above_tile : ∀ α i, tileEnd α ≤ i → (rankProfile α).rankProfile i = 0
  profile_depth_le_scale_depth : ∀ α, (rankProfile α).n ≤ sc.n
  Qs : Finset Nat.Primes
  aux_prime_conditions : ∀ Q ∈ Qs, IsDiscriminantCoprimePrime L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (tileEnd α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  component_modulus_factorization : ∀ α, componentModulus α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  full_modulus_eq_component_mul_tail : ∀ α, commonModulus = componentModulus α * v' α
  tower_factor_lower_bound : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((rankProfile α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  scale_pow_le_inner_factor : sc.T ^ c ≤ (v₁ : ℝ)
  aux_prime_product_lower_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  dim_mul_log_full_modulus_le_z : (Fintype.card w.D : ℝ) * Real.log commonModulus ≤ z
  entropy_cap_le_T : z ≤ sc.T
  tileProjectivePair : ∀ α, w.HasApproximateProjectivePair sc₁ 1 (componentModulus α) (g.intervalBlockDigitProfile (iA α) (tileEnd α))
  JB : ∀ α, w.HasApproximateProjectivePair sc σ commonModulus ((rankProfile α).prefixRankDropProfile (iA α))
  R : ℝ
  boxBoundA : ℝ
  boxBoundB : ℝ
  ε : ℝ
  tile_box_approximation : w.HasRationalDigitBoxApproximation tileProjectivePair R boxBoundA ε
  limit_box_approximation : w.HasRationalDigitBoxApproximation JB R boxBoundB ε
  one_le_box_radius : 1 ≤ R
  box_radius_pow_le_beta : R ^ c ≤ g.β
  box_bound_a_le_G : boxBoundA ≤ sc.G
  box_bound_b_le_G : boxBoundB ≤ sc.G
  box_error_nonneg : 0 ≤ ε
  box_error_le_one : ε ≤ 1
  Ps : Finset (LiftedFiltration L)
  frobenius_prime_conditions : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.fieldConstant < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (tileEnd α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → LiftedFiltration L → ℝ
  primeWeightCap : LiftedFiltration L → ℝ
  weight_eq_zero_or_in_range : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  weight_le_prime_cap : ∀ α p, s α p ≤ primeWeightCap p
  prime_cap_nonneg : ∀ p, 0 ≤ primeWeightCap p
  a₂ : ℝ
  replicated_log_size_le : g.β / sc.T ≤ a₂
  replication_count_upper_bound : a₂ ≤ g.β * sc.T
  replication_size_lower_bound : ∀ α, g.β * Real.exp (tileEnd α * g.η) ≤ a₂
  sc' : DigitApproximationScales
  auxiliaryScale : DigitApproximationScales
  refinedScale : DigitApproximationScales
  replicated_box_error_le : DigitApproximationScales
  inner' : IsPowerScaleExtension w c₁ 20 sc g sc'
  power_scale_extension : IsPowerScaleExtension w c₁ k sc g refinedScale
  n₁' : auxiliaryScale.n = 1
  ω₁' : auxiliaryScale.ω = sc'.ω
  T₁' : auxiliaryScale.T = sc'.T
  e₁' : auxiliaryScale.e = sc'.e
  τ₁' : auxiliaryScale.τ = sc'.τ
  replication_error_bound : auxiliaryScale.G = sc'.G
  aux_scale_capacity_bound : auxiliaryScale.lo = sc'.lo
  Y₁' : auxiliaryScale.Y = sc'.Y
  prime_cap_sum_bound : replicated_box_error_le.n = 1
  replication_count_pos : replicated_box_error_le.ω = refinedScale.ω
  aux_scale_compatibility : replicated_box_error_le.T = refinedScale.T
  replicated_norm_bound : replicated_box_error_le.e = refinedScale.e
  replication_capacity_bound : replicated_box_error_le.τ = refinedScale.τ
  prime_weight_sum_bound : replicated_box_error_le.G = refinedScale.G
  aux_weight_nonneg : replicated_box_error_le.lo = refinedScale.lo
  aux_weight_le_beta_mul_T : replicated_box_error_le.Y = refinedScale.Y
  N : ℕ
  replicated_card_bound : 0 < N
  aux_weight_lower_bound : sc'.T ^ c₁ ≤ N
  aux_weight_size_bound : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

open Classical in
/-- The prime local point family obtained by embedding the given points on a finite support and zero elsewhere. -/
def localFamilyOfFinset (Ps : Finset (LiftedFiltration L)) (x : LiftedFiltration L → h.W.M.F) : h.PrimeLocalPointFamily where
  supp := Ps
  n := fun p ↦ (h.toPlaceEmbedding p).centeredFiltrationLift (if p ∈ Ps then x p else 0)
  integerMatrixDegreeDefect := fun p ↦ ((h.toPlaceEmbedding p).centered_lift_metric_and_slope _ 0).2.1

theorem local_family_of_finset_supp Ps (x : LiftedFiltration L → h.W.M.F) : (localFamilyOfFinset Ps x).supp = Ps := rfl

theorem local_family_of_finset_apply_of_mem {Ps} x {p} (hp : p ∈ Ps) :
    (localFamilyOfFinset Ps x).n p = (h.toPlaceEmbedding p).centeredFiltrationLift (x p) := by
  simp [localFamilyOfFinset, hp]

/-- Bounds the size of a finitely supported local point family by the weighted sum of its radial norm bounds. -/
theorem local_family_size_le_weighted_sum {Ps} (x : LiftedFiltration L → h.W.M.F) (M : LiftedFiltration L → ℝ)
    (hM : ∀ p ∈ Ps, radialNorm (x p).centerBySlopeMoment ≤ M p) : h.weightedLocalPointDistance (localFamilyOfFinset Ps x) ≤ ∑ p ∈ Ps, h.normalizedPrimeLogWeight p * M p := by
  unfold NumberFieldLocalShuktaData.weightedLocalPointDistance
  rw [local_family_of_finset_supp]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [local_family_of_finset_apply_of_mem x hp, (h.toPlaceEmbedding p).dist_centered_lift_origin]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

section Digits
variable {D : Type} [Fintype D]

def lowerFrameTruncation componentModulus {q} (x : modularBasisCoordinates D q) : modularBasisCoordinates D componentModulus := fun j ↦ (((x j).val : ℕ) : ZMod componentModulus)

/-- The coordinatewise quotient by the prefix modulus reduced modulo the tail radix. -/
def tailDigits (componentModulus v' : ℕ) {q} (x : modularBasisCoordinates D q) : D → ZMod v' := fun j ↦ (((x j).val / componentModulus : ℕ) : ZMod v')

/-- The middle digit block obtained by removing the lower radix after reduction modulo the first two radices. -/
def middleDigits (m0 M : ℕ) {q} (x : modularBasisCoordinates D q) : modularBasisCoordinates D M :=
  fun j ↦ ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

/-- The pair of digit blocks above and below the selected middle block of modular coordinates. -/
def outerDigits (m0 M v : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : (D → ZMod v) × modularBasisCoordinates D m0 :=
  (fun j ↦ (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j ↦ (((x j).val : ℕ) : ZMod m0))

/-- The outer digits retained after reducing the modular coordinates to the component modulus. -/
def truncatedOuterDigits (m0 M v₁ componentModulus : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : (D → ZMod v₁) × modularBasisCoordinates D m0 :=
  (fun j ↦ ((((lowerFrameTruncation componentModulus x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j ↦ (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- The basis vector contributed by the upper and lower digit blocks outside the middle block. -/
def outerDigitShift (b : Module.Basis D ℤ O) (m0 M : ℕ) {v} (r : (D → ZMod v) × modularBasisCoordinates D m0) :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

/-- The basis vector reconstructed from the lower digits and the upper digits reduced modulo the inner radix. -/
def truncatedOuterShift (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v} (r : (D → ZMod v) × modularBasisCoordinates D m0) :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace ModularSampleArithmetic

variable {D : Type}

private theorem middle_digits_truncation {q m M v : ℕ} [NeZero (m * M * v)]
    (x : modularBasisCoordinates D q) :
    middleDigits m M (lowerFrameTruncation (m * M * v) x) = middleDigits m M x := by
  funext j
  simp [middleDigits, lowerFrameTruncation, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m * M) v)]

private theorem truncated_outer_digits_eq {q m M v : ℕ} [NeZero (m * M * v)]
    (x : modularBasisCoordinates D q) :
    truncatedOuterDigits m M v (m * M * v) x = outerDigits m M v (lowerFrameTruncation (m * M * v) x) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simp [truncatedOuterDigits, outerDigits, lowerFrameTruncation, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m M).mul_right v)]

private theorem outer_high_lt {q m M v : ℕ} [NeZero q] [NeZero m] [NeZero M]
    (hq : q = m * M * v) (a : ZMod q) : a.val / (m * M) < v :=
  div_lt_of_lt_mul_right (Nat.mul_pos (Nat.pos_of_neZero m) (Nat.pos_of_neZero M)) (hq ▸ a.val_lt)

/-- Splitting coordinates into prefix and quotient digits gives a bijection for a factored modulus. -/
theorem bijective_prefix_tail_digits (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (componentModulus v' : ℕ) [NeZero q] [NeZero componentModulus] [NeZero v']
    (hq : q = componentModulus * v') : Function.Bijective (fun x : modularBasisCoordinates D q ↦ (lowerFrameTruncation componentModulus x, tailDigits componentModulus v' x)) := by
  subst q
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦ ?_, by simp [mul_pow]⟩
  funext j
  apply ZMod.val_injective
  refine nat_eq_of_mod_and_div_eq (nat_mod_eq_of_zmod_cast_eq (congrFun (congrArg Prod.fst h) j)) ?_
  have e := congrArg (fun p ↦ (p.2 j).val) h
  simpa [tailDigits, ZMod.val_natCast_of_lt (div_lt_of_lt_mul_right (Nat.pos_of_neZero componentModulus) (ZMod.val_lt (x j))),
    ZMod.val_natCast_of_lt (div_lt_of_lt_mul_right (Nat.pos_of_neZero componentModulus) (ZMod.val_lt (y j)))] using e

/-- The decomposition into middle and outer modular digit blocks is bijective. -/
theorem bijective_middle_outer_digits D [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : modularBasisCoordinates D q ↦ (middleDigits m0 M x, outerDigits m0 M v x)) := by
  subst q
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦ ?_, by simp [mul_pow]; ring⟩
  funext j
  apply ZMod.val_injective
  have hmid (a : ℕ) : a % (m0 * M) / m0 < M :=
    div_lt_of_lt_mul_right (Nat.pos_of_neZero m0) (Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_neZero m0) (Nat.pos_of_neZero M)))
  have h1 := congrArg (fun p ↦ (p.1 j).val) h
  have h2 := congrArg (fun p ↦ (p.2.1 j).val) h
  have h3 := nat_mod_eq_of_zmod_cast_eq (congrArg (fun p ↦ p.2.2 j) h)
  refine nat_eq_of_mod_and_div_eq (k := m0 * M) (nat_eq_of_mod_and_div_eq (k := m0) ?_ ?_) ?_
  · simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)] using h3
  · simpa [middleDigits, ZMod.val_natCast_of_lt (hmid (x j).val), ZMod.val_natCast_of_lt (hmid (y j).val)] using h1
  · simpa [outerDigits, ZMod.val_natCast_of_lt (outer_high_lt rfl (x j)),
      ZMod.val_natCast_of_lt (outer_high_lt rfl (y j))] using h2

/-- The decomposition into middle, truncated outer and tail digit blocks is bijective. -/
theorem bijective_middle_truncated_outer_tail (D : Type) [Fintype D] [DecidableEq D] {q componentModulus : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero componentModulus]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') :
    Function.Bijective (fun x : modularBasisCoordinates D q ↦ (middleDigits m0 M x, truncatedOuterDigits m0 M v₁ componentModulus x, tailDigits componentModulus v' x)) := by
  subst componentModulus
  have h := ((Equiv.prodCongr
    (Equiv.ofBijective _ (bijective_middle_outer_digits D m0 M v₁ rfl)) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)).bijective.comp (bijective_prefix_tail_digits D (m0 * M * v₁) v' hq)
  convert h using 1
  funext x
  exact Prod.ext (middle_digits_truncation x).symm (Prod.ext (truncated_outer_digits_eq x) rfl)

end ModularSampleArithmetic

section Laws
open ModularSampleArithmetic

variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' componentModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero componentModulus] [NeZero q]

private theorem split_outer_digits (hq : q = m0 * M * v₁ * v') (x : modularBasisCoordinates D q) :
    let r := outerDigits m0 M (v₁ * v') x
    ((lowerFrameTruncation v₁ r.1, r.2), tailDigits v₁ v' r.1) =
      (truncatedOuterDigits m0 M v₁ (m0 * M * v₁) x, tailDigits (m0 * M * v₁) v' x) := by
  have hv (j : D) : (x j).val / (m0 * M) < v₁ * v' :=
    outer_high_lt (by rw [hq, mul_assoc]) (x j)
  refine Prod.ext (Prod.ext ?_ rfl) ?_ <;> funext j
  · simp only [lowerFrameTruncation, outerDigits, truncatedOuterDigits, ZMod.val_natCast_of_lt (hv j),
      ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mul_right_div_self, Nat.mod_mod]
  · simp [tailDigits, outerDigits, ZMod.val_natCast_of_lt (hv j), Nat.div_div_eq_div_mul]

/-- The full outer digits induce the same equivalence relation as the truncated outer digits together with the tail. -/
theorem ker_outer_digits_eq_ker_split_outer (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') :
    Setoid.ker (outerDigits m0 M (v₁ * v') : modularBasisCoordinates D q → _) =
      Setoid.ker (fun x ↦ (truncatedOuterDigits m0 M v₁ componentModulus x, tailDigits componentModulus v' x)) := by
  subst componentModulus
  let split := fun r : (D → ZMod (v₁ * v')) × modularBasisCoordinates D m0 ↦
    ((lowerFrameTruncation v₁ r.1, r.2), tailDigits v₁ v' r.1)
  have hinj : Function.Injective split := by
    intro a b h
    have h1 := congrArg (fun p ↦ p.1.1) h
    have h2 := congrArg Prod.snd h
    have h3 := congrArg (fun p ↦ p.1.2) h
    exact Prod.ext ((bijective_prefix_tail_digits D v₁ v' rfl).1 (Prod.ext h1 h2)) h3
  refine Setoid.ext fun x y ↦ ?_
  change _ = _ ↔ _ = _
  simpa only [split, split_outer_digits hq] using (hinj.eq_iff (a := outerDigits m0 M (v₁ * v') x) (b := outerDigits m0 M (v₁ * v') y)).symm

/-- The prefix and tail digits of a uniform modular sample are jointly uniform. -/
theorem uniform_prefix_tail_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω ↦ lowerFrameTruncation componentModulus (X ω)) (fun ω ↦ tailDigits componentModulus v' (X ω))) := ModularSampleArithmetic.locally_uniform_comp_bijective hX (ModularSampleArithmetic.bijective_prefix_tail_digits D componentModulus v' hq)

/-- The middle digits, truncated outer digits and tail digits of a uniform sample are jointly uniform. -/
theorem uniform_middle_truncated_outer_tail (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (fun ω ↦ (middleDigits m0 M (X ω), truncatedOuterDigits m0 M v₁ componentModulus (X ω), tailDigits componentModulus v' (X ω))) := ModularSampleArithmetic.locally_uniform_comp_bijective hX (ModularSampleArithmetic.bijective_middle_truncated_outer_tail D m0 M v₁ v' hA hq)

/-- The middle and truncated outer digits of a uniform sample are jointly uniform. -/
theorem uniform_middle_truncated_outer_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω ↦ middleDigits m0 M (X ω)) (fun ω ↦ truncatedOuterDigits m0 M v₁ componentModulus (X ω))) := DigitProbabilityLemmas.locally_uniform_fst_of_pair
  (DigitProbabilityLemmas.locally_uniform_comp_equiv
    (uniform_middle_truncated_outer_tail hA hq hX) (Equiv.prodAssoc _ _ _).symm)

variable {O : Type} [CommRing O]

private theorem lift_eq_middle_add_outer {v : ℕ} [NeZero v] (hq : q = m0 * M * v)
    (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) +
      outerDigitShift b m0 M (outerDigits m0 M v x) := by
  rw [liftModularBasisVector, liftModularBasisVector, outerDigitShift, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmid : (x j).val % (m0 * M) / m0 < M :=
    div_lt_of_lt_mul_right (Nat.pos_of_neZero m0) (Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_neZero m0) (Nat.pos_of_neZero M)))
  simp only [middleDigits, outerDigits, ZMod.val_natCast, Nat.mod_eq_of_lt hmid,
    Nat.mod_eq_of_lt (outer_high_lt hq (x j)), zsmul_eq_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  exact_mod_cast (congrArg (fun n : ℕ ↦ (n : O) * b j) (mixed_radix_nat_decomposition m0 M (x j).val)) |>.trans (by push_cast; ring)

/-- Decomposes the lifted vector into the scaled middle digits and the shift contributed by the outer digits. -/
theorem lift_eq_mul_middle_add_outer_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + outerDigitShift b m0 M (outerDigits m0 M (v₁ * v') x) := lift_eq_middle_add_outer (hq.trans (by rw [hA, mul_assoc])) b x

/-- Decomposes the lifted prefix into the scaled middle digits and the shift from its truncated outer digits. -/
theorem lift_prefix_eq_middle_add_outer_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b (lowerFrameTruncation componentModulus x) = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + outerDigitShift b m0 M (truncatedOuterDigits m0 M v₁ componentModulus x) := by
  subst componentModulus
  simpa only [middle_digits_truncation, ← truncated_outer_digits_eq] using
    (lift_eq_middle_add_outer rfl b (lowerFrameTruncation (m0 * M * v₁) x))

/-- Expresses the lifted prefix using the middle digits and the truncated shift of the full outer digits. -/
theorem lift_prefix_eq_middle_add_cut_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b (lowerFrameTruncation componentModulus x) = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + truncatedOuterShift b m0 M v₁ (outerDigits m0 M (v₁ * v') x) := by
  subst componentModulus
  rw [lift_prefix_eq_middle_add_outer_shift rfl hq]
  congr 1
  have h := congrArg Prod.fst (split_outer_digits hq x)
  dsimp only at h
  rw [← h]
  simp only [outerDigitShift, truncatedOuterShift, lowerFrameTruncation, ZMod.val_natCast]

end Laws


end ShuktaAnalysis.Field
end
end
end
