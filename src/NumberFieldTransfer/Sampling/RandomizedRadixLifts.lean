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
def randomizedRadixResidue (s : ℕ) {N N₁ : ℕ} (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) : modularBasisCoordinates D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

/-- Subtracts the randomized high digits from the original quotient in each coordinate. -/
def randomizedRadixQuotient (s : ℕ) {N N₁ : ℕ} (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) : modularBasisCoordinates D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem divisor_pos_of_nonzero_multiple {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem div_quotient_ne_zero_of_dvd {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (divisor_pos_of_nonzero_multiple hs₁)).ne'

private theorem radix_residue_val_eq {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s))
    (j : D) : (randomizedRadixResidue s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨div_quotient_ne_zero_of_dvd hs₁⟩
  have hs0 : 0 < s := divisor_pos_of_nonzero_multiple hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem radix_quotient_val_eq_of_no_borrow {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : modularBasisCoordinates D N} {r : modularBasisCoordinates D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (randomizedRadixQuotient s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := divisor_pos_of_nonzero_multiple hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold randomizedRadixQuotient
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

/-- The randomized radix split is a bijection between the original and split coordinate pairs when the radix divides the two moduli. -/
private theorem randomized_radix_split_bijective {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : modularBasisCoordinates D N × modularBasisCoordinates D (N₁ / s) => (randomizedRadixResidue s p.1 p.2, randomizedRadixQuotient s p.1 p.2) := by
  have hs0 : 0 < s := divisor_pos_of_nonzero_multiple hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [radix_residue_val_eq hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [radix_residue_val_eq hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have hOrderOrSquareRelation : r = r' := funext hr
    subst hOrderOrSquareRelation
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [radix_residue_val_eq hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [randomizedRadixQuotient, sub_left_inj] at e2
      have hb : ∀ y : modularBasisCoordinates D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have hDualPairEq := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at hDualPairEq
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, hDualPairEq]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [modularBasisCoordinates, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem uniform_zmod_val_lt_prob_le {N : ℕ} [NeZero N] (N₁ : ℕ) :
    SharedLabelAssignment.uniformEventProb (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold SharedLabelAssignment.uniformEventProb
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem radix_residue_val_mod_eq {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) (j : D) :
    (randomizedRadixResidue s x r j).val % s = (x j).val % s := by
  rw [radix_residue_val_eq hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Splitting an independent uniform pair into a residue with randomized high digits and a compensating quotient gives a uniform pair. -/
theorem uniform_randomized_radix_split {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)} (hL : IsLocallyUniform L)
    (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) :
    IsLocallyUniform (commonRefinement (fun ω => randomizedRadixResidue s (L ω) (R₁ ω)) fun ω => randomizedRadixQuotient s (L ω) (R₁ ω)) := by
  have hp : IsLocallyUniform (commonRefinement L R₁) := locally_uniform_pair_iff.mpr ⟨hL, hR, hOriginalAndRadixNoiseIndep⟩
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hp (Equiv.ofBijective _ (randomized_radix_split_bijective (D := D) hs hs₁))

/-- The randomized radix split is jointly uniform and preserves independence from any variable independent of its inputs. -/
theorem randomized_radix_split_uniform_indep {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)} (hL : IsLocallyUniform L)
    (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) {Θ : Type} {W : DigitSampleSpace → Θ} (hW : Indep (commonRefinement L R₁) W) :
    IsLocallyUniform (commonRefinement (fun ω => randomizedRadixResidue s (L ω) (R₁ ω)) fun ω => randomizedRadixQuotient s (L ω) (R₁ ω)) ∧
      Indep (commonRefinement (fun ω => randomizedRadixResidue s (L ω) (R₁ ω)) fun ω => randomizedRadixQuotient s (L ω) (R₁ ω)) W := by
  refine ⟨uniform_randomized_radix_split hs hs₁ hL hR hOriginalAndRadixNoiseIndep, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (randomizedRadixResidue s (L ω) (R₁ ω), randomizedRadixQuotient s (L ω) (R₁ ω)) = (randomizedRadixResidue s (L ω') (R₁ ω'), randomizedRadixQuotient s (L ω') (R₁ ω'))
  rw [h.1, h.2]

/-- The probability that the two randomized radix components fail to recombine as integral lifts is bounded by the basis size times the modulus ratio. -/
theorem radix_split_lift_error_prob_le (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)}
    (hL : IsLocallyUniform L) (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) :
    uniformEventProb (fun ω => liftModularBasisVector b (L ω) ≠ liftModularBasisVector b (randomizedRadixResidue s (L ω) (R₁ ω)) + (s : O) * liftModularBasisVector b (randomizedRadixQuotient s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, liftModularBasisVector b (L ω) ≠ liftModularBasisVector b (randomizedRadixResidue s (L ω) (R₁ ω)) + (s : O) * liftModularBasisVector b (randomizedRadixQuotient s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω hSideCondition
    by_contra hcon
    push_neg at hcon
    refine hSideCondition ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [liftModularBasisVector, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [radix_residue_val_eq hs₁, radix_quotient_val_eq_of_no_borrow hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (DigitProbability.uniform_event_prob_mono hsub).trans ?_
  have hU : DigitFiltrations.uniformEventProb (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, DigitFiltrations.uniformEventProb (fun ω => (L ω j).val < N₁) := by
    unfold DigitFiltrations.uniformEventProb
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : IsLocallyUniform (fun ω j => (fun j ω => L ω j) j ω) := hL
  have hPiCoordMap : ∀ j, DigitFiltrations.uniformEventProb (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [DigitProbabilityLemmas.event_prob_of_locally_uniform ((locally_uniform_pi_iff.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact uniform_zmod_val_lt_prob_le N₁
  calc ∑ j, DigitFiltrations.uniformEventProb (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => hPiCoordMap j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularTranslationProbability

theorem uniformEventProb_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, uniformEventProb (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (DigitProbability.eventProb_eq_zero_of_forall_not fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (DigitProbability.eventProb_le_add_of_covered (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem uniform_modular_basis_coordinate {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) (j : D) :
    IsLocallyUniform (fun ω => X ω j) :=
  ((locally_uniform_pi_iff (E := fun (j : D) (ω : DigitSampleSpace) => X ω j)).1 hX).1 j

theorem lift_modular_translate_eq_of_no_wrap (b : Module.Basis D ℤ O) {q : ℕ} (x : modularBasisCoordinates D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    liftModularBasisVector b (translateModularCoords b x t) = liftModularBasisVector b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [liftModularBasisVector, translateModularCoords, reduceBasisCoords, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end ModularTranslationProbability

open ModularTranslationProbability in
theorem prob_lift_translate_ne_add_le (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X)
    {t : DigitSampleSpace → O} (hi : Indep X t) {B : ℝ} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    uniformEventProb (fun ω => liftModularBasisVector b (translateModularCoords b (X ω) (t ω)) ≠ liftModularBasisVector b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have hCoordinateErrorBound : ∀ j, uniformEventProb (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    DigitProbability.eventProb_modular_wrap_le (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (uniform_modular_basis_coordinate hX j)
      (hi.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => hB ω j)
  calc uniformEventProb _ ≤ uniformEventProb (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine DigitProbability.uniform_event_prob_mono fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (lift_modular_translate_eq_of_no_wrap b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), uniformEventProb (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      uniformEventProb_exists_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), (B / q) := Finset.sum_le_sum fun j _ => hCoordinateErrorBound j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularCoordinateCasts

theorem modular_sample_eval_heq {m n : ℕ} (hmn : m = n) {F : DigitSampleSpace → modularBasisCoordinates D m} {G : DigitSampleSpace → modularBasisCoordinates D n} (h : HEq F G) (o : DigitSampleSpace) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem lift_modular_vector_eq_of_heq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : modularBasisCoordinates D m}
    {y : modularBasisCoordinates D n} (h : HEq x y) : liftModularBasisVector b x = liftModularBasisVector b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end ModularCoordinateCasts

/-- Replaces one modular sample and updates its index modulus while retaining the other samples with the appropriate casts. -/
def updateModularSample {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    ∀ α, DigitSampleSpace → modularBasisCoordinates D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (fixedEntryIndex α)

def externalCoordinates {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) : DigitSampleSpace → ∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α) :=
  fun o α => fixedEntryIndex α o

theorem updated_modulus_ne_zero (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem update_modular_sample_of_ne_heq {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) {α : κ}
    (h : α ≠ α₀) : HEq (updateModularSample fixedEntryIndex α₀ X α) (fixedEntryIndex α) := by
  simp only [updateModularSample, dif_neg h]
  exact cast_heq _ _

theorem update_modular_sample_self_heq {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    HEq (updateModularSample fixedEntryIndex α₀ X α₀) X := by
  simp only [updateModularSample, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem lift_updated_sample_at_index {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α))
    (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    (fun o => liftModularBasisVector b (updateModularSample fixedEntryIndex α₀ X α₀ o)) = fun o => liftModularBasisVector b (X o) := by
  funext o
  exact ModularCoordinateCasts.lift_modular_vector_eq_of_heq b (Function.update_self α₀ M N)
    (ModularCoordinateCasts.modular_sample_eval_heq (Function.update_self α₀ M N) (update_modular_sample_self_heq fixedEntryIndex α₀ X) o)

theorem uniform_coordinate_partition {N : κ → ℕ} [∀ α, NeZero (N α)] {fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)} (α₀ : κ)
    (h : IsLocallyUniform fun o α => fixedEntryIndex α o) : IsLocallyUniform (commonRefinement (fixedEntryIndex α₀) (externalCoordinates fixedEntryIndex α₀)) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt α₀ fun α => modularBasisCoordinates D (N α))

theorem uniform_update_and_aux_of_external {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : DigitSampleSpace → modularBasisCoordinates D M} {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement (commonRefinement X Z) (externalCoordinates fixedEntryIndex α₀))) :
    haveI := updated_modulus_ne_zero N α₀ M
    IsLocallyUniform fun o => ((fun α => updateModularSample fixedEntryIndex α₀ X α o), Z o) := by
  haveI := updated_modulus_ne_zero N α₀ M
  have hM : modularBasisCoordinates D M = modularBasisCoordinates D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α) = modularBasisCoordinates D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (modularBasisCoordinates D M × Γ) × (∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α)) ≃
      (∀ α, modularBasisCoordinates D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => modularBasisCoordinates D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := DigitProbabilityLemmas.locally_uniform_comp_equiv h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (ModularCoordinateCasts.modular_sample_eval_heq (Function.update_self α M N) (update_modular_sample_self_heq fixedEntryIndex α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (ModularCoordinateCasts.modular_sample_eval_heq (Function.update_of_ne hα M N) (update_modular_sample_of_ne_heq fixedEntryIndex α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem uniform_update_of_external {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : DigitSampleSpace → modularBasisCoordinates D M} (h : IsLocallyUniform (commonRefinement X (externalCoordinates fixedEntryIndex α₀))) :
    haveI := updated_modulus_ne_zero N α₀ M
    IsLocallyUniform fun o α => updateModularSample fixedEntryIndex α₀ X α o := by
  haveI := updated_modulus_ne_zero N α₀ M
  have integerNodeProjectiveConv : IsLocallyUniform (commonRefinement (commonRefinement X fun _ => ()) (externalCoordinates fixedEntryIndex α₀)) := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv h
      ((Equiv.prodCongr (Equiv.prodPUnit (modularBasisCoordinates D M)).symm (Equiv.refl _)))
    exact this
  have := DigitProbabilityLemmas.locally_uniform_comp_equiv (uniform_update_and_aux_of_external fixedEntryIndex α₀ (Z := fun _ => ()) integerNodeProjectiveConv)
    (Equiv.prodPUnit (∀ α, modularBasisCoordinates D (Function.update N α₀ M α)))
  exact this

theorem uniform_of_fiberwise_coordinate_update {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ)
    {X : DigitSampleSpace → modularBasisCoordinates D (N α₀)} (h : IsLocallyUniform (commonRefinement X (externalCoordinates fixedEntryIndex α₀))) :
    IsLocallyUniform fun o α => Function.update fixedEntryIndex α₀ X α o := by
  have h' := DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt α₀ fun α => modularBasisCoordinates D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, externalCoordinates, Function.update_of_ne hα]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.ModularKernelLifts
open Shukta DigitFiltrations ShuktaAnalysis.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularCoordinateCongruences

theorem basis_repr_lift_modular_vector (b : Module.Basis D ℤ O) {q : ℕ} (y : modularBasisCoordinates D q) (j : D) :
    b.repr (liftModularBasisVector b y) j = ((y j).val : ℤ) := by
  unfold liftModularBasisVector
  rw [b.repr_sum_self]

theorem basis_repr_nat_mul (b : Module.Basis D ℤ O) (q : ℕ) (t : O) (j : D) :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem reduce_basis_coords_add (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    reduceBasisCoords b q (t + t') = reduceBasisCoords b q t + reduceBasisCoords b q t' := by
  funext j; simp [reduceBasisCoords]

theorem modular_basis_repr_sub (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    reduceBasisCoords b q (t - t') = reduceBasisCoords b q t - reduceBasisCoords b q t' := by
  funext j; simp [reduceBasisCoords]

theorem modular_basis_repr_modulus_mul_eq_zero (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : reduceBasisCoords b q ((q : O) * t) = 0 := by
  funext j; simp [reduceBasisCoords, basis_repr_nat_mul]

theorem reduce_basis_coords_eq_zero_iff (b : Module.Basis D ℤ O) (q : ℕ) (t : O) :
    reduceBasisCoords b q t = 0 ↔ ∃ e : O, t = (q : O) * e := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [reduceBasisCoords] using congrFun h j)
    refine ⟨∑ j, (b.repr t j / q) • b j, ?_⟩
    apply b.repr.injective
    ext j
    rw [basis_repr_nat_mul, b.repr_sum_self, Int.mul_ediv_cancel' (hd j)]
  · rintro ⟨e, rfl⟩
    exact modular_basis_repr_modulus_mul_eq_zero b q e

theorem modular_repr_eq_iff_sub_eq_mul (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    reduceBasisCoords b q t = reduceBasisCoords b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← reduce_basis_coords_eq_zero_iff b q (t - t'), modular_basis_repr_sub, sub_eq_zero]

theorem modular_repr_mul_congr (b : Module.Basis D ℤ O) {q : ℕ} (π : O) {t t' : O}
    (h : reduceBasisCoords b q t = reduceBasisCoords b q t') : reduceBasisCoords b q (π * t) = reduceBasisCoords b q (π * t') := by
  obtain ⟨e, he⟩ := (modular_repr_eq_iff_sub_eq_mul b q t t').1 h
  rw [modular_repr_eq_iff_sub_eq_mul]
  exact ⟨π * e, by rw [← mul_sub, he]; ring⟩

theorem reduce_basis_coords_lift (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : modularBasisCoordinates D q) :
    reduceBasisCoords b s (liftModularBasisVector b y) = fun j => ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (liftModularBasisVector b y) j : ℤ) : ZMod s) = _
  rw [basis_repr_lift_modular_vector, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem reduce_lift_translate_repr_of_dvd (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : modularBasisCoordinates D q) (t : O) :
    reduceBasisCoords b s (liftModularBasisVector b (translateModularCoords b x t)) = reduceBasisCoords b s (liftModularBasisVector b x + t) := by
  rw [reduce_basis_coords_lift b h, reduce_basis_coords_add, reduce_basis_coords_lift b h]
  funext j
  simp only [translateModularCoords, reduceBasisCoords, Pi.add_apply, map_add, map_intCast]

theorem reduce_lift_sub_repr_of_dvd (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (r : modularBasisCoordinates D q) (a : O) :
    reduceBasisCoords b s (liftModularBasisVector b (r - reduceBasisCoords b q a)) = reduceBasisCoords b s (liftModularBasisVector b r - a) := by
  rw [reduce_basis_coords_lift b h, modular_basis_repr_sub, reduce_basis_coords_lift b h]
  funext j
  simp only [reduceBasisCoords, Pi.sub_apply, map_sub, map_intCast]

/-- The number of modular lifts in the specified congruence class is one when the low coordinates agree and zero otherwise. -/
theorem card_modular_coset_lifts_eq_indicator (b : Module.Basis D ℤ O) {s M N : ℕ} [NeZero N] [NeZero M]
    (hNM : N = s * M) (u : O) (c : modularBasisCoordinates D N) :
    (Finset.univ.filter fun z : modularBasisCoordinates D M => reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z) = c).card =
      if reduceBasisCoords b s u = reduceBasisCoords b s (liftModularBasisVector b c) then 1 else 0 := by
  have hs : (s : ℤ) ≠ 0 := by
    intro h0
    apply NeZero.ne N
    rw [hNM, show s = 0 by exact_mod_cast h0, zero_mul]
  have hIterationScaleProductBound : (N : ℤ) = s * M := by rw [hNM]; push_cast; ring
  have key : ∀ z : modularBasisCoordinates D M, reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z) = c ↔
      ∀ j, (N : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := by
    intro z
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [reduceBasisCoords, basis_repr_nat_mul, basis_repr_lift_modular_vector, map_add]
  have hBasisResidueEqIffDvd : reduceBasisCoords b s u = reduceBasisCoords b s (liftModularBasisVector b c) ↔ ∀ j, (s : ℤ) ∣ ((c j).val : ℤ) - b.repr u j := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp only [reduceBasisCoords, basis_repr_lift_modular_vector]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
  have inj : ∀ z z' : modularBasisCoordinates D M, reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z) = c →
      reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z') = c → z = z' := by
    intro z z' hz hz'
    rw [key] at hz hz'
    funext j
    have h1 := dvd_sub (hz' j) (hz j)
    have e : (s : ℤ) * (((z j).val : ℤ) - (z' j).val) =
        (((c j).val : ℤ) - (b.repr u j + s * (z' j).val)) -
          (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) := by ring
    have h2 : (s : ℤ) * M ∣ s * (((z j).val : ℤ) - (z' j).val) := by rw [← hIterationScaleProductBound, e]; exact h1
    have h3 := Int.dvd_of_mul_dvd_mul_left hs h2
    have h4 : (((z' j).val : ℤ) : ZMod M) = (((z j).val : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
    simpa using h4.symm
  split_ifs with hc
  · have hd := hBasisResidueEqIffDvd.1 hc
    obtain ⟨k, hk⟩ : ∃ k : D → ℤ, ∀ j, (s : ℤ) * k j = ((c j).val : ℤ) - b.repr u j :=
      ⟨fun j => (((c j).val : ℤ) - b.repr u j) / s, fun j => Int.mul_ediv_cancel' (hd j)⟩
    have h0 : reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b (fun j => (k j : ZMod M))) = c := by
      rw [key]
      intro j
      have hm : (M : ℤ) ∣ k j - (((k j : ZMod M)).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp
      have e : ((c j).val : ℤ) - (b.repr u j + s * ((k j : ZMod M).val : ℤ)) =
          s * (k j - ((k j : ZMod M).val : ℤ)) := by rw [mul_sub, hk]; ring
      rw [hIterationScaleProductBound, e]
      exact mul_dvd_mul_left _ hm
    rw [Finset.card_eq_one]
    refine ⟨fun j => (k j : ZMod M), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => inj _ _ hz h0, fun hz => hz ▸ h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    rw [hBasisResidueEqIffDvd]
    intro j
    have h1 := (key z).1 hz j
    have h2 : (s : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := dvd_trans ⟨M, hIterationScaleProductBound⟩ h1
    have e : ((c j).val : ℤ) - b.repr u j =
        (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) + s * (z j).val := by ring
    rw [e]
    exact dvd_add h2 (dvd_mul_right _ _)

open Classical in
/-- The fibers of multiplication by a kernel generator in modular coordinates have the zero-fiber size on the reduction kernel and are empty elsewhere. -/
theorem card_modular_mul_fiber_eq_of_kernel {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π : O}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hRefinementBound : s ∣ ρ) (w : O) :
    (Finset.univ.filter fun r : modularBasisCoordinates D ρ => reduceBasisCoords b s (π * liftModularBasisVector b r) = reduceBasisCoords b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : modularBasisCoordinates D ρ => reduceBasisCoords b s (π * liftModularBasisVector b r) = 0).card
      else 0 := by
  split_ifs with hw
  · have hmem : w ∈ Ideal.span {π, (s : O)} := by rw [hπ]; exact hw
    obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 hmem
    have hwa : reduceBasisCoords b s w = reduceBasisCoords b s (π * a) := by
      rw [← hae, reduce_basis_coords_add, mul_comm e, modular_basis_repr_modulus_mul_eq_zero,     add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (reduceBasisCoords b ρ a)) fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    rw [modular_repr_mul_congr b π (reduce_lift_sub_repr_of_dvd b hRefinementBound r a),       mul_sub, modular_basis_repr_sub, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply hw
    obtain ⟨f, hf⟩ := (modular_repr_eq_iff_sub_eq_mul b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨liftModularBasisVector b r, f, by linear_combination -hf⟩
    rw [hπ] at hmem
    exact (RingHom.mem_ker).1 hmem

end ModularCoordinateCongruences

open ModularCoordinateCongruences

open Classical in
/-- The two-stage modular lift has a common fiber size over outputs with the prescribed residue and has empty fibers over all other outputs. -/
theorem exists_uniform_kernel_lift_fiber_card {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) (hRefinementBound : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : modularBasisCoordinates D N₁) (c : modularBasisCoordinates D N),
      (Finset.univ.filter fun hSecondFlatRepresentative : modularBasisCoordinates D ρ × modularBasisCoordinates D M =>
        reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b hSecondFlatRepresentative.1)) + (s : O) * liftModularBasisVector b hSecondFlatRepresentative.2) = c).card =
        if ι (liftModularBasisVector b c) = ι (liftModularBasisVector b x) then K₀ else 0 := by
  refine ⟨(Finset.univ.filter fun r : modularBasisCoordinates D ρ => reduceBasisCoords b s (π * liftModularBasisVector b r) = 0).card, fun x c => ?_⟩
  have e1 : ∀ r : modularBasisCoordinates D ρ,
      (∑ z : modularBasisCoordinates D M, if reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b r)) + (s : O) * liftModularBasisVector b z) = c then 1 else 0) =
        if reduceBasisCoords b s (π * liftModularBasisVector b r) = reduceBasisCoords b s (liftModularBasisVector b c - liftModularBasisVector b x) then 1 else 0 := by
    intro r
    have hCoefficientCondition : reduceBasisCoords b s (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b r))) = reduceBasisCoords b s (liftModularBasisVector b c) ↔
        reduceBasisCoords b s (π * liftModularBasisVector b r) = reduceBasisCoords b s (liftModularBasisVector b c - liftModularBasisVector b x) := by
      rw [reduce_lift_translate_repr_of_dvd b hRadixDvdIntermediateModulus, reduce_basis_coords_add, modular_basis_repr_sub, eq_sub_iff_add_eq, add_comm]
    rw [← Finset.card_filter, card_modular_coset_lifts_eq_indicator b hNM]
    exact if_congr hCoefficientCondition rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => e1 r,
    ← Finset.card_filter, card_modular_mul_fiber_eq_of_kernel b ι hπ hRefinementBound, map_sub, sub_eq_zero]

end ShuktaAnalysis.Field.ModularKernelLifts
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field.ModularKernelLifts
open Shukta DigitFiltrations ShuktaAnalysis.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ScaledLiftCoordinates

theorem lift_add_scaled_lift_eq_basis_sum (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : modularBasisCoordinates D q) (z : modularBasisCoordinates D M) :
    liftModularBasisVector b y + (s : O) * liftModularBasisVector b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [liftModularBasisVector, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem lift_modular_repr_eq_of_coeff_bounds (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    liftModularBasisVector b (reduceBasisCoords b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [liftModularBasisVector, reduceBasisCoords, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem card_modular_wrap_le_abs_shift {s M N₁ : ℕ} [NeZero M] (hRadixDvdIntermediateModulus : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := hRadixDvdIntermediateModulus
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end ScaledLiftCoordinates

open ScaledLiftCoordinates ShuktaAnalysis.Field.ModularTranslation in
/-- An independent uniform high-digit shift produces a wrap with probability at most the basis size times the intermediate-to-final modulus ratio. -/
theorem scaled_lift_wrap_prob_le (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁} {T : DigitSampleSpace → O} {Z' : DigitSampleSpace → modularBasisCoordinates D M}
    (integerNodeProjectiveConv : IsLocallyUniform Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    uniformEventProb (fun ω => liftModularBasisVector b (reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω))) ≠
      liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have hCoordinateErrorBound : ∀ j, uniformEventProb (fun ω => s * M ≤ (translateModularCoords b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (DigitProbability.eventProb_le_uniform_fiber_card (uniform_of_distinct_digit_coordinates integerNodeProjectiveConv j) hij
      (fun guardedStatusWeight c => s * M ≤ (translateModularCoords b guardedStatusWeight.1 guardedStatusWeight.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => card_modular_wrap_le_abs_shift hRadixDvdIntermediateModulus hs (ZMod.val_lt (translateModularCoords b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div hRadixDvdIntermediateModulus (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc uniformEventProb _ ≤ uniformEventProb (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (translateModularCoords b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine DigitProbability.uniform_event_prob_mono fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [lift_add_scaled_lift_eq_basis_sum]
        refine lift_modular_repr_eq_of_coeff_bounds b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        uniformEventProb (fun ω => s * M ≤ (translateModularCoords b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := fin_prob_exists_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => hCoordinateErrorBound j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field.ModularKernelLifts
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations
open Shukta.DigitFiltrations.DigitProbability Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem map_eq_of_modular_repr_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : reduceBasisCoords b q t = reduceBasisCoords b q t') : ι t = ι t' := by
  have h1 : reduceBasisCoords b q (t - t') = 0 := by
    have e := map_sub (reduceBasisCoordsHom b q) t t'
    simp only [reduce_basis_coords_hom_apply] at e
    rw [e, h, sub_self]
  rw [reduce_basis_coords_eq_zero_iff] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem kernel_generators_mem_of_span_eq {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem nat_multiple_mem_reduction_kernel {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem map_lifts_eq_of_low_digits_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : modularBasisCoordinates D q} {l : modularBasisCoordinates D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (liftModularBasisVector b x) = ι (liftModularBasisVector b l) := by
  apply map_eq_of_modular_repr_eq ι b hs
  funext j
  simp only [reduceBasisCoords, basis_repr_lift_modular_vector, Int.cast_natCast]
  exact hx j

private theorem map_lift_modular_repr_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (liftModularBasisVector b (reduceBasisCoords b q t)) = ι t :=
  map_eq_of_modular_repr_eq ι b hq (reduce_basis_coords_lift b _)

private theorem map_modular_translate_of_modulus_mem_ker {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : modularBasisCoordinates D q) (t : O) : ι (liftModularBasisVector b (translateModularCoords b x t)) = ι (liftModularBasisVector b x) + ι t := by
  rw [← map_add]
  apply map_eq_of_modular_repr_eq ι b hq
  rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift]
  rfl

/-- Adds the two kernel shifts to the input modular vector and returns the coordinates modulo the final modulus. -/
def randomizedKernelLift (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : modularBasisCoordinates D N₁) (r : modularBasisCoordinates D ρ)
    (z : modularBasisCoordinates D M) : modularBasisCoordinates D N :=
  reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b r)) + (s : O) * liftModularBasisVector b z)

/-- When the low coordinates agree, the randomized kernel lift has the residue of the specified comparison vector. -/
theorem kernel_lift_reduction_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {x : modularBasisCoordinates D N₁}
    {l : modularBasisCoordinates D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : modularBasisCoordinates D ρ)
    (z : modularBasisCoordinates D M) : ι (liftModularBasisVector b (randomizedKernelLift b π s N x r z)) = ι (liftModularBasisVector b l) := by
  obtain ⟨hKernelGeneratorCondition, hsk⟩ := kernel_generators_mem_of_span_eq hπ
  have hUniformIndexBounds := nat_multiple_mem_reduction_kernel hsk (show s ∣ N from ⟨M, hNM⟩)
  have hIntermediateModulusMemKernel := nat_multiple_mem_reduction_kernel hsk hRadixDvdIntermediateModulus
  unfold randomizedKernelLift
  rw [map_lift_modular_repr_eq ι b hUniformIndexBounds, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    map_modular_translate_of_modulus_mem_ker ι b hIntermediateModulusMemKernel, map_mul, RingHom.mem_ker.mp hKernelGeneratorCondition, zero_mul, add_zero]
  exact map_lifts_eq_of_low_digits_eq ι b hsk hx

/-- The randomized kernel lift is uniform and independent of the external sample when its starting residue has the stated independence. -/
theorem kernel_lift_uniform_and_indep {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) (hRefinementBound : s ∣ ρ)
    {L : DigitSampleSpace → modularBasisCoordinates D N} (hL : IsLocallyUniform L) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : DigitSampleSpace → modularBasisCoordinates D ρ} {Z' : DigitSampleSpace → modularBasisCoordinates D M} (hKernelNoisePairUniform : IsLocallyUniform fun ω => (R ω, Z' ω)) {Δ : Type} {W : DigitSampleSpace → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (hResidueIndepExternal : Indep (fun ω => ι (liftModularBasisVector b (L ω))) W) :
    IsLocallyUniform (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨hKernelGeneratorCondition, hsk⟩ := kernel_generators_mem_of_span_eq hπ
  have hUniformIndexBounds := nat_multiple_mem_reduction_kernel hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := ModularKernelLifts.exists_uniform_kernel_lift_fiber_card ι b hπ hNM hRadixDvdIntermediateModulus hRefinementBound (D := D)
  have hK : ∀ (x : modularBasisCoordinates D N₁) (c : modularBasisCoordinates D N),
      (Finset.univ.filter fun e : modularBasisCoordinates D ρ × modularBasisCoordinates D M => randomizedKernelLift b π s N x e.1 e.2 = c).card =
        if ι (liftModularBasisVector b c) = ι (liftModularBasisVector b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × modularBasisCoordinates D N × modularBasisCoordinates D N₁ => p.2.2)
  have hAdaptedCoordinatePairUniform : ∀ ω, ι (liftModularBasisVector b (X₁ ω)) = ι (liftModularBasisVector b (L ω)) := fun ω => map_lifts_eq_of_low_digits_eq ι b hsk (hX ω)
  have key : ∀ (c : modularBasisCoordinates D N) (w : Δ),
      uniformEventProb (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (modularBasisCoordinates D ρ × modularBasisCoordinates D M) * uniformEventProb (fun ω => ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b c)) *
          uniformEventProb (fun ω => W ω = w) := by
    intro c w
    have e1 := eventProb_eq_uniform_slice_average hKernelNoisePairUniform hi (fun (externalAndInputValues : Δ × modularBasisCoordinates D N × modularBasisCoordinates D N₁) (e : modularBasisCoordinates D ρ × modularBasisCoordinates D M) =>
      randomizedKernelLift b π s N externalAndInputValues.2.2 e.1 e.2 = c ∧ externalAndInputValues.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : modularBasisCoordinates D ρ × modularBasisCoordinates D M, uniformEventProb (fun ω => randomizedKernelLift b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : modularBasisCoordinates D N₁, if randomizedKernelLift b π s N x e.1 e.2 = c then uniformEventProb (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => randomizedKernelLift b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.commonRefinement hW).comp (fun p => randomizedKernelLift b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [eventProb_eq_sum_of_finite_values hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact DigitProbabilityLemmas.fin_prob_congr fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact digit_prob_eq_zero_of_false fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have hFirstDerivedBound : ∀ x : modularBasisCoordinates D N₁, (∑ e : modularBasisCoordinates D ρ × modularBasisCoordinates D M,
        if randomizedKernelLift b π s N x e.1 e.2 = c then uniformEventProb (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (liftModularBasisVector b c) = ι (liftModularBasisVector b x) then (K₀ : ℝ) * uniformEventProb (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [hFirstDerivedBound]
    have hA' : Loc fun ω => ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b c) ∧ W ω = w :=
      (hL.1.commonRefinement hW).comp (fun p => ι (liftModularBasisVector b p.1) = ι (liftModularBasisVector b c) ∧ p.2 = w)
    have hSecondDerivedBound : (∑ x : modularBasisCoordinates D N₁, if ι (liftModularBasisVector b c) = ι (liftModularBasisVector b x) then (K₀ : ℝ) * uniformEventProb (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * uniformEventProb (fun ω => ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b c) ∧ W ω = w) := by
      rw [eventProb_eq_sum_of_finite_values hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine DigitProbabilityLemmas.fin_prob_congr fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← hAdaptedCoordinatePairUniform ω, h.2]
        exact hx.symm
      · have h0 : uniformEventProb (fun ω => (ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          digit_prob_eq_zero_of_false fun ω h => hx (by rw [← h.2, hAdaptedCoordinatePairUniform ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [hSecondDerivedBound]
    have hOutputRelation := eventProb_indep_and_value_eq_mul hResidueIndepExternal (fun k => k = ι (liftModularBasisVector b c)) w
    rw [hOutputRelation]
    ring
  have hLocalDependence : Loc fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.commonRefinement hKernelNoisePairUniform.1).comp (fun p => randomizedKernelLift b π s N p.1 p.2.1 p.2.2)
  obtain ⟨externalRangeFintype, hExternalRangeFinset⟩ := exists_finset_cover_of_local hW
  have hKernelLiftValueProbFormula : ∀ c : modularBasisCoordinates D N, uniformEventProb (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (modularBasisCoordinates D ρ × modularBasisCoordinates D M) * uniformEventProb (fun ω => ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b c)) := by
    intro c
    have hA : Loc fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) = c := hLocalDependence.comp (fun d => d = c)
    rw [eventProb_eq_sum_of_finite_values hA hW hExternalRangeFinset]
    simp_rw [key]
    rw [← Finset.mul_sum, sum_fiber_dens_eq_one hW hExternalRangeFinset, mul_one]
  have hAdditivityLaw : ∀ a a' : modularBasisCoordinates D N, ι (liftModularBasisVector b (a + a')) = ι (liftModularBasisVector b a) + ι (liftModularBasisVector b a') := by
    intro a a'
    rw [← map_add]
    apply map_eq_of_modular_repr_eq ι b hUniformIndexBounds
    rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift, reduce_basis_coords_lift]
  have h0 : ι (liftModularBasisVector b (0 : modularBasisCoordinates D N)) = 0 := by
    have := hAdditivityLaw 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : modularBasisCoordinates D N, (Finset.univ.filter fun l : modularBasisCoordinates D N => ι (liftModularBasisVector b l) = ι (liftModularBasisVector b c)).card =
      (Finset.univ.filter fun l : modularBasisCoordinates D N => ι (liftModularBasisVector b l) = ι (liftModularBasisVector b (0 : modularBasisCoordinates D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := hAdditivityLaw (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination hAdditivityLaw l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : modularBasisCoordinates D N, uniformEventProb (fun ω => ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b c)) =
      uniformEventProb (fun ω => ι (liftModularBasisVector b (L ω)) = ι (liftModularBasisVector b (0 : modularBasisCoordinates D N))) := by
    intro c
    have ha := uniform_event_prob_comp_equiv hL.1 (fun l => ι (liftModularBasisVector b l) = ι (liftModularBasisVector b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := uniform_event_prob_comp_equiv hL.1 (fun l => ι (liftModularBasisVector b l) = ι (liftModularBasisVector b (0 : modularBasisCoordinates D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : modularBasisCoordinates D N, uniformEventProb (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (modularBasisCoordinates D N) := by
    have hPointwiseSquaredBound : ∀ c : modularBasisCoordinates D N, uniformEventProb (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        uniformEventProb (fun ω => randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [hKernelLiftValueProbFormula, hKernelLiftValueProbFormula, hpr c]
    have hsum := sum_fiber_dens_eq_one hLocalDependence (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [hPointwiseSquaredBound] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [hPointwiseSquaredBound c]
    have hpos : (0 : ℝ) < Fintype.card (modularBasisCoordinates D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨hLocalDependence, hκ⟩, hLocalDependence, hW, fun c w => ?_⟩
  rw [key, hKernelLiftValueProbFormula]

/-- Bounds the probability that the lifted randomized kernel representative differs from the sum of the intermediate lift and the scaled high digits. -/
theorem kernel_lift_wrap_prob_le (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁} {R : DigitSampleSpace → modularBasisCoordinates D ρ} {Z' : DigitSampleSpace → modularBasisCoordinates D M}
    (integerNodeProjectiveConv : IsLocallyUniform Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    uniformEventProb (fun ω => liftModularBasisVector b (randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      liftModularBasisVector b (translateModularCoords b (X₁ ω) (π * liftModularBasisVector b (R ω))) + (s : O) * liftModularBasisVector b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  ModularKernelLifts.scaled_lift_wrap_prob_le b hNM hRadixDvdIntermediateModulus integerNodeProjectiveConv
    (indep_of_right_factor hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

/-- Bounds the combined norm and approximation terms in the shift estimate by the comparison base to power negative thirty-one. -/
theorem shift_error_terms_le_base_neg_pow {comparisonBase β tripleWindowVariable nN placedSectionNormSq : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 1 ≤ β) (hLocalRealizationWitness : β ≤ tripleWindowVariable) (hScalarNeZero : 0 ≤ nN)
    (hN : nN ≤ comparisonBase ^ 6) (hDistinguishedDigitCondition : 0 ≤ placedSectionNormSq) (hU : placedSectionNormSq ≤ comparisonBase ^ 6) :
    comparisonBase ^ (-40 : ℤ) * (nN + placedSectionNormSq) / 2 + 12 * (β * comparisonBase ^ (-140 : ℤ)) / ((comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable) +
      2 * comparisonBase ^ (-200 : ℤ) / comparisonBase ^ (-40 : ℤ) ≤ comparisonBase ^ (-31 : ℤ) := by
  have hTargetNonzero : 0 < comparisonBase := by linarith
  have hSummationOrLowerBound : 1 ≤ comparisonBase := by linarith
  have hSideCondition : comparisonBase ≠ 0 := hTargetNonzero.ne'
  have hFiniteProbeScaleSign : 0 < tripleWindowVariable := by linarith
  have hp : ∀ k : ℤ, 0 < comparisonBase ^ k := fun k => zpow_pos hTargetNonzero k
  have h1 : comparisonBase ^ (-40 : ℤ) * (nN + placedSectionNormSq) / 2 ≤ comparisonBase ^ (-34 : ℤ) := by
    have hTerminalRelation : comparisonBase ^ (-40 : ℤ) * comparisonBase ^ (6 : ℕ) = comparisonBase ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hSideCondition]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * comparisonBase ^ (-140 : ℤ)) / ((comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable) ≤ 12 * comparisonBase ^ (-60 : ℤ) := by
    have hsq : (comparisonBase ^ (-40 : ℤ)) ^ 2 * comparisonBase ^ (-60 : ℤ) = comparisonBase ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hSideCondition]; norm_num
    have hq : 0 < (comparisonBase ^ (-40 : ℤ)) ^ 2 * comparisonBase ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left hLocalRealizationWitness hq.le
    nlinarith
  have h3 : 2 * comparisonBase ^ (-200 : ℤ) / comparisonBase ^ (-40 : ℤ) = 2 * comparisonBase ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ hSideCondition]; norm_num
  have hSPow60Bound : comparisonBase ^ (-60 : ℤ) ≤ comparisonBase ^ (-34 : ℤ) := zpow_le_zpow_right₀ hSummationOrLowerBound (by norm_num)
  have hBaseNegPowOneSixtyLeThirtyFour : comparisonBase ^ (-160 : ℤ) ≤ comparisonBase ^ (-34 : ℤ) := zpow_le_zpow_right₀ hSummationOrLowerBound (by norm_num)
  have h31 : comparisonBase ^ (3 : ℕ) * comparisonBase ^ (-34 : ℤ) = comparisonBase ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hSideCondition]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ comparisonBase ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have hAuxiliaryPowerEstimate : (15 : ℝ) ≤ comparisonBase ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right hAuxiliaryPowerEstimate (hp (-34)).le
  linarith

/-- A lower bound on the mesh size gives a lower bound on beta times one minus the exponential of the negative mesh. -/
theorem beta_div_twice_base_le_exp_gap {comparisonBase η β : ℝ} (hT : 0 < comparisonBase) (hη : comparisonBase⁻¹ ≤ η) (hLogarithmicWidthBound : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * comparisonBase) ≤ (1 - Real.exp (-η)) * β := by
  have hEtaPos : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : comparisonBase⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * comparisonBase) = (comparisonBase⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem twice_base_neg_pow_le_succ_zpow {comparisonBase : ℝ} (hT : 2 ≤ comparisonBase) : 2 * comparisonBase ^ (-31 : ℤ) ≤ comparisonBase ^ (-30 : ℤ) := by
  have hTargetNonzero : 0 < comparisonBase := by linarith
  have h : comparisonBase ^ (-30 : ℤ) = comparisonBase ^ (-31 : ℤ) * comparisonBase := by
    rw [← zpow_add_one₀ hTargetNonzero.ne']; norm_num
  have hp := zpow_pos hTargetNonzero (-31 : ℤ)
  rw [h]; nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_slopes_insert_update {Λ : IsAdmissibleReindexing K} {N : Finset (OnePoint K)} {s : OnePoint K} (hs : s ∉ N)
    (z : OnePoint K → M.F) (x : M.F) (ξ : CompletedFamilyFiltration Λ M) [DecidableEq (OnePoint K)] :
    CompletedFamilyFiltration.divisorDegree (insert s N) (Function.update z s x) ξ = CompletedFamilyFiltration.divisorDegree N z ξ + CompletedFamilyFiltration.asymptoticJetPairing s x ξ := by
  unfold CompletedFamilyFiltration.divisorDegree
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N, CompletedFamilyFiltration.asymptoticJetPairing w (Function.update z s x w) ξ = ∑ w ∈ N, CompletedFamilyFiltration.asymptoticJetPairing w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

/-- Bounds the scalar gap by ten times the error using the finite cardinality lower bound and the infinity scale restriction. -/
theorem scalar_probe_gap_le_ten_error {L H q δ o G c : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hH : H ≤ q * L / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ho : 0 ≤ o) (hqc : q * c ≤ G) (hG : L * G ≤ 2 * (1 + δ) * o * L + H * ((1 + δ) * o + c)) : c ≤ 10 * o := by
  by_contra hc
  push_neg at hc
  have hScalarSignOrAnnihilation : 0 < q := by linarith
  have h1 : q * (10 * o) < q * c := mul_lt_mul_of_pos_left hc hScalarSignOrAnnihilation
  have h2 : 0 ≤ (q - 1) * o := mul_nonneg (by linarith) ho
  have h3 : 0 ≤ (1 - δ) * o := mul_nonneg (by linarith) ho
  have h4 : 0 ≤ q * ((1 - δ) * o) := mul_nonneg hScalarSignOrAnnihilation.le h3
  have hX : 0 < q * c / 2 - 2 * (1 + δ) * o - q * (1 + δ) * o / 2 := by nlinarith
  have hQuadraticBudgetTerm := mul_pos hL hX
  have h5 : L * (q * c) ≤ L * G := mul_le_mul_of_nonneg_left hqc hL.le
  have hTerminalRelation : H * ((1 + δ) * o + c) ≤ q * L / 2 * ((1 + δ) * o + c) :=
    mul_le_mul_of_nonneg_right hH (by nlinarith)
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
  have seven_le_prime : 0 ≤ (1 - δ) * o * L := mul_nonneg (mul_nonneg (by linarith) ho) hL.le
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hCombinedNormErrorFactorNonneg : 0 ≤ δ * L ^ 2 * o₁ * (1 - δ ^ 2 / 2) := mul_nonneg (by positivity) (by linarith)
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
  have hL : (0 : ℝ) < tripleWindowVariable := by exact_mod_cast hLocalRealizationWitness
  have hH : (0 : ℝ) < HI := by exact_mod_cast hFirstDigitEntropy
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hDerivedBoundOrVanishing : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  obtain ⟨χ, hChosenProfileEq⟩ : ∃ χ : FrobeniusFamilyFiltration p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.HasFiniteFiltrationDegree := hChosenProfileEq ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = CompletedFamilyFiltration.asymptoticJetPairing v z ξ + δ * CompletedFamilyFiltration.asymptoticJetPairing v z η - CompletedFamilyFiltration.asymptoticJetPairing v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨firstParamAssignment, hZeroInnerProd⟩ : ∃ firstParamAssignment : OnePoint K → M.F, ∀ v,
      g v (tripleWindowVariable • Fs v) ≤ g v (firstParamAssignment v) ∧ g v ((δ * tripleWindowVariable) • Φ v) ≤ g v (firstParamAssignment v) :=
    ⟨fun v => if g v (tripleWindowVariable • Fs v) ≤ g v ((δ * tripleWindowVariable) • Φ v) then (δ * tripleWindowVariable) • Φ v else tripleWindowVariable • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have hSideCondition : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hMinimizerCondition⟩ := V.exists_min_image (fun v => g v (firstParamAssignment v)) hSideCondition
  have hqc : (V.card : ℝ) * g w (firstParamAssignment w) ≤ ∑ v ∈ V, g v (firstParamAssignment v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (firstParamAssignment v)) (g w (firstParamAssignment w)) hMinimizerCondition
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (firstParamAssignment v) = ∑ v ∈ V, CompletedFamilyFiltration.asymptoticJetPairing v (firstParamAssignment v) ξ + δ * ∑ v ∈ V, CompletedFamilyFiltration.asymptoticJetPairing v (firstParamAssignment v) η -
      ∑ v ∈ V, CompletedFamilyFiltration.asymptoticJetPairing v (firstParamAssignment v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := CompletedFamilyFiltration.objective_add_le_box (insert OnePoint.infty V) (Function.update firstParamAssignment OnePoint.infty (HI • infinityProbeFiltration)) hξ (hη.smul δ)
  rw [← hChosenProfileEq, CompletedFamilyFiltration.filtration_objective_smul] at hb
  simp only [sum_slopes_insert_update hV] at hb
  unfold CompletedFamilyFiltration.divisorDegree at hb
  have h1 := slope_sub_defect_le_fiber_pairing p OnePoint.infty w (HI • infinityProbeFiltration) hχ
  rw [cone_pairing_smul_right] at h1
  have hScaledTargetInfinitySlopeLower := mul_le_mul_of_nonneg_left hTargetInfinitySlopeLower hd.le
  have hG : ∑ v ∈ V, g v (firstParamAssignment v) ≤ HI * conePairing (χ.evaluationFiber w) infinityProbeFiltration - HI * distinguishedProfileMass + o + δ * o := by
    rw [hsum]
    linarith
  have hA := MetricCone.pairing_sum_le_pairing_box (χ.evaluationFiber w) infinityProbeFiltration (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.pairing_opposite_add_nonpos (χ.evaluationFiber w)
  have hD := CompletedFamilyFiltration.inner_le_eval_inner χ (CompletedFamilyFiltration.constantLift _ T') w
  rw [CompletedFamilyFiltration.eval_const_filtration] at hD
  have hE := MetricCone.pairing_sum_le_pairing_box (CompletedFamilyFiltration.constantLift _ T') ξ (δ • η)
  rw [← hChosenProfileEq, cone_pairing_smul_right, cone_pairing_comm (CompletedFamilyFiltration.constantLift _ T') ξ, cone_pairing_comm (CompletedFamilyFiltration.constantLift _ T') η, cone_pairing_comm (CompletedFamilyFiltration.constantLift _ T') χ] at hE
  have hB := CompletedFamilyFiltration.slope_pairing_le_fiber_pairing χ w (tripleWindowVariable • Fs w)
  rw [cone_pairing_smul_left, cone_pairing_comm (Fs w)] at hB
  have hFirstComparisonBound := (hZeroInnerProd w).1
  rw [hg] at hFirstComparisonBound
  have statusSide := mul_le_mul_of_nonneg_left (hTargetFiniteSlopeLower w hw) hd.le
  have hLinearCostLeWidth : tripleWindowVariable * baseAndLeftProfileMass - o + δ * (tripleWindowVariable * U - o) - g w (firstParamAssignment w) ≤ tripleWindowVariable * conePairing (χ.evaluationFiber w) (Fs w) := by
    linarith [hSourceFiniteSlopeLower w hw]
  have hCombinedUpperLe : conePairing (χ.evaluationFiber w) infinityProbeFiltration ≤ -conePairing ξ (CompletedFamilyFiltration.constantLift _ T') - δ * conePairing η (CompletedFamilyFiltration.constantLift _ T') - conePairing (χ.evaluationFiber w) (Fs w) := by
    linarith
  have firstCoordinate := mul_le_mul_of_nonneg_left hG hL.le
  have hResidueModulusGeTwo := mul_le_mul_of_nonneg_left hCombinedUpperLe (mul_pos hL hH).le
  have hUpperEstimate := mul_le_mul_of_nonneg_left hSourceDualPairingLower hL.le
  have fourVertexTensor := mul_le_mul_of_nonneg_left hTargetDualPairingLower (mul_pos hL hd).le
  have hSizeEstimate := mul_le_mul_of_nonneg_left hLinearCostLeWidth hH.le
  have hNormOrOrbitWitness : (tripleWindowVariable : ℝ) * ∑ v ∈ V, g v (firstParamAssignment v) ≤
      2 * (1 + δ) * o * tripleWindowVariable + HI * ((1 + δ) * o + g w (firstParamAssignment w)) := by
    linarith
  have hSelectedWitnessEq : g w (firstParamAssignment w) ≤ 10 * o :=
    scalar_probe_gap_le_ten_error hL (by exact_mod_cast hq) hInfinityScaleLeHalfFiniteTotal hd.le hDerivedBoundOrVanishing ho hqc hNormOrOrbitWitness
  have hgt := (hZeroInnerProd w).2
  rw [hg] at hgt
  have ha := hSourceSectionSlopeLower w hw
  push_cast at ha
  have hlip := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm η w (tripleWindowVariable • u w) ((δ * tripleWindowVariable) • Φ w)
  have hSecondComparisonInequality : dist (tripleWindowVariable • u w) ((δ * tripleWindowVariable) • Φ w) ^ 2 ≤ (tripleWindowVariable : ℝ) ^ 2 * U + ((δ : ℝ) * tripleWindowVariable) ^ 2 * N -
      2 * tripleWindowVariable * (δ * tripleWindowVariable) * e := by
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, radial_norm_smul, cone_pairing_smul_smul, mul_pow, mul_pow, hu w hw, hΦ w hw, cone_pairing_comm (u w)]
    push_cast
    have := he w hw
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
    rw [hChosenProfileEq, MetricCone.radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right]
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

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem valuationFiltrationPairingSum (s : OnePoint K) (θ ε : ℝ≥0) (hParameterPositive : 0 < θ) (hParameterAtMostOne : θ < 1) (hε : 0 < ε) {m o localProfileTolerance : ℝ}
    {z₀ y : M.F} {ζ : FrobeniusFamilyFiltration p M}
    (h1 : m / θ - o ≤ CompletedFamilyFiltration.asymptoticJetPairing s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * radialNorm y ^ 2 - o ≤ CompletedFamilyFiltration.asymptoticJetPairing s ((ε / (1 - θ)) • y) ζ)
    (h3 : conePairing z₀ y ≤ m) (h4 : dist (ζ.evaluationFiber s) y ≤ localProfileTolerance) :
    ε * radialNorm y ^ 2 - o - radialNorm z₀ * localProfileTolerance ≤ CompletedFamilyFiltration.asymptoticJetPairing s (z₀ ⊞₂ ε • y) ζ - CompletedFamilyFiltration.asymptoticJetPairing s z₀ ζ := by
  have hMixingParameterLtOne : (θ : ℝ) < 1 := by exact_mod_cast hParameterAtMostOne
  have hMixingParameterPosReal : (0 : ℝ) < θ := by exact_mod_cast hParameterPositive
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub hParameterAtMostOne.le
  have hSideCondition : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have hGeomOrGeodesic : CompleteCAT0Space.geodesicInterpolate (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [MetricCone.geodesic_interpolate_eq_box _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ hParameterPositive.ne',
      mul_div_cancel₀ _ hSideCondition, one_smul]
  have hcon := CompletedFamilyFiltration.slope_pairing_has_pairing_properties (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [hGeomOrGeodesic] at hcon
  have hFiberCardOrComparison := CompletedFamilyFiltration.slope_pairing_le_fiber_pairing (ξ := ζ) (s := s) (z := z₀)
  have hlip := MetricCone.cone_pairing_sub_le_norm_mul_dist z₀ (ζ.evaluationFiber s) y
  have hNormMulFiberDistanceLe : radialNorm z₀ * dist (ζ.evaluationFiber s) y ≤ radialNorm z₀ * localProfileTolerance :=
    mul_le_mul_of_nonneg_left h4 (MetricCone.radial_norm_nonneg z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * radialNorm y ^ 2 - o) = ε * radialNorm y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have hIntersectionComparison := mul_le_mul_of_nonneg_left h1 hMixingParameterPosReal.le
  have hComplementaryIdentity := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at hIntersectionComparison
  rw [e2] at hComplementaryIdentity
  linarith

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : FrobeniusFamilyFiltration p M}
    (hPreservedCondition : ValuedFiltration.IsOppositeFiltration z₀ n') (hk : ValuedFiltration.IsSplitAlongFiltration z₀ n' y)
    (hPairingComparison : ε * radialNorm y ^ 2 - g ≤ CompletedFamilyFiltration.asymptoticJetPairing s (z₀ ⊞₂ ε • y) ζ - CompletedFamilyFiltration.asymptoticJetPairing s z₀ ζ)
    (hζ : radialNorm ζ ^ 2 ≤ radialNorm y ^ 2 + o₁) (hω : ω.HasFiniteFiltrationDegree) (hβ : β ≤ CompletedFamilyFiltration.asymptoticJetPairing s z₀ ω - ω.degreeDefect)
    (hFiberCardOrComparison : dist (ω.evaluationFiber w) y' ≤ o₂) (hβ' : -β' ≤ conePairing y' n') :
    ε * conePairing ζ ω ≤ ε * conePairing y' y + β' - β + o₂ * (radialNorm z₀ + ε * radialNorm y) +
      radialNorm ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at hPairingComparison
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * radialNorm y := by rw [hz₁, dist_left_box_eq_radial_norm, radial_norm_smul]
  have hPairingEstimate := CompletedFamilyFiltration.pairing_sub_ge_inner_sub_error (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [CompletedFamilyFiltration.completed_filtration_pairing_smul, CompletedFamilyFiltration.completed_filtration_pairing_smul, radial_norm_smul, cone_pairing_smul_left, hdist] at hPairingEstimate
  have hsq : (ε * radialNorm y) ^ 2 + (ε * radialNorm ζ) ^ 2 - 2 * (ε * CompletedFamilyFiltration.asymptoticJetPairing s z₁ ζ - ε * CompletedFamilyFiltration.asymptoticJetPairing s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hPairingComparison hε
    nlinarith
  have hScaleIdentity := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (radial_norm_nonneg ω)
  have transportSlotNode := slope_sub_defect_le_fiber_pairing p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans hFiberCardOrComparison
  have hfy : conePairing (ω.evaluationFiber w) z₁ - conePairing y' z₁ ≤ radialNorm z₁ * o₂ := by
    have h := cone_pairing_sub_le_norm_mul_dist z₁ (ω.evaluationFiber w) y'
    rw [cone_pairing_comm z₁, cone_pairing_comm z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hFiberCardOrComparison (radial_norm_nonneg _))
  have hnz : radialNorm z₁ ≤ radialNorm z₀ + ε * radialNorm y := by
    have hs := radial_norm_sq_box z₀ (ε • y)
    have hcs := (abs_le.mp (abs_cone_pairing_le_mul_norm z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [radial_norm_smul] at hs hcs
    nlinarith [radial_norm_nonneg z₀, radial_norm_nonneg y, radial_norm_nonneg z₁, mul_nonneg hε (radial_norm_nonneg y)]
  have hfo : radialNorm z₁ * o₂ ≤ o₂ * (radialNorm z₀ + ε * radialNorm y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have branchPlace : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, cone_box_comm z₀, ValuedFiltration.IsOppositeFiltration.box_box_opposite_cancel hPreservedCondition (ValuedFiltration.IsOppositeFiltration.is_split_along_smul hPreservedCondition hk ε)]
  have hConvolutionClosed := pairing_sum_le_pairing_box y' z₁ n'
  rw [branchPlace, cone_pairing_smul_right] at hConvolutionClosed
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * radialNorm ω = radialNorm ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem frobenius_up_add_apply (a b : ℕ) (s : OnePoint K) :
    (IsAdmissibleReindexing.frobeniusAction K p).up (a + b) s = (IsAdmissibleReindexing.frobeniusAction K p).up a ((IsAdmissibleReindexing.frobeniusAction K p).up b s) := by
  unfold IsAdmissibleReindexing.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem forward_point_twist_zero (s : OnePoint K) : (IsAdmissibleReindexing.frobeniusAction K p).up 0 s = s := by
  simp [IsAdmissibleReindexing.up]

theorem frobenius_action_q_eq_prime : (IsAdmissibleReindexing.frobeniusAction K p).q = p := by
  rfl

variable (j : ℕ)

theorem frobenius_iterate_section_formula (ξ : FrobeniusFamilyFiltration p M) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ).extendedFiltrationDegree = ((IsAdmissibleReindexing.frobeniusAction K p).q : ENNReal) ^ j * ξ.extendedFiltrationDegree := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (CompletedFamilyFiltration.forward_twist_filtration_invariants ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem frobenius_iterate_preserves_finiteness {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) : ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ).HasFiniteFiltrationDegree := by
  simp only [CompletedFamilyFiltration.HasFiniteFiltrationDegree] at hξ ⊢
  rw [frobenius_iterate_section_formula]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem frobenius_pull_degree_defect {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) : ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ).degreeDefect = ((IsAdmissibleReindexing.frobeniusAction K p).q : ℝ) ^ j * ξ.degreeDefect := by
  simp only [CompletedFamilyFiltration.degreeDefect]
  rw [frobenius_iterate_section_formula, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem frobenius_pull_evaluation_fiber (ξ : FrobeniusFamilyFiltration p M) (s : OnePoint K) : ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ).evaluationFiber s = ξ.evaluationFiber ((IsAdmissibleReindexing.frobeniusAction K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, CompletedFamilyFiltration.eval_forward_twist_filtration, ← frobenius_up_add_apply, show 1 + j = j + 1 from add_comm 1 j]

/-- Relates a slope pairing after iterating Frobenius to the original pairing using the prime-power rescaling of its filtration argument. -/
theorem frobenius_iterate_scaled_slope_pairing (ξ : FrobeniusFamilyFiltration p M) (s : OnePoint K) (z : M.F) :
    CompletedFamilyFiltration.asymptoticJetPairing s ((((IsAdmissibleReindexing.frobeniusAction K p).q ^ j : ℕ) : ℝ≥0) • z) ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ) =
      ((IsAdmissibleReindexing.frobeniusAction K p).q : ℝ) ^ j * CompletedFamilyFiltration.asymptoticJetPairing ((IsAdmissibleReindexing.frobeniusAction K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((IsAdmissibleReindexing.frobeniusAction K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((IsAdmissibleReindexing.frobeniusAction K p).q : ℝ≥0) • ((((IsAdmissibleReindexing.frobeniusAction K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (CompletedFamilyFiltration.forward_twist_filtration_invariants ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ) ξ s
      ((((IsAdmissibleReindexing.frobeniusAction K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← frobenius_up_add_apply]
    ring

theorem frobenius_action_constant_lift (y : M.F) : CompletedFamilyFiltration.frobeniusAction (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction K p) y) = CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction K p) y := by
  apply CompletedFamilyFiltration.completed_filtration_ext_eval
  intro s
  rw [CompletedFamilyFiltration.eval_forward_twist_filtration, CompletedFamilyFiltration.eval_const_filtration, CompletedFamilyFiltration.eval_const_filtration]

theorem frobenius_iterate_constant_pairing (ξ : FrobeniusFamilyFiltration p M) (y : M.F) : conePairing ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ) (CompletedFamilyFiltration.constantLift _ y) = conePairing ξ (CompletedFamilyFiltration.constantLift _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (CompletedFamilyFiltration.forward_twist_filtration_invariants ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ) (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction K p) y)
      OnePoint.infty 0).1
    rw [frobenius_action_constant_lift] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem radial_norm_frobenius_iterate (ξ : FrobeniusFamilyFiltration p M) : radialNorm ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ) = radialNorm ξ := by
  rw [← CompletedFamilyFiltration.norm_completed_filtration_eval ((CompletedFamilyFiltration.frobeniusAction (Λ := IsAdmissibleReindexing.frobeniusAction K p) (M := M))^[j] ξ) OnePoint.infty, frobenius_pull_evaluation_fiber, CompletedFamilyFiltration.norm_completed_filtration_eval]

theorem frobenius_iterate_up_infty : (IsAdmissibleReindexing.frobeniusAction K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem frobenius_up_coe (a : K) : (IsAdmissibleReindexing.frobeniusAction K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [IsAdmissibleReindexing.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (IsAdmissibleReindexing.frobeniusAction K p).field_equiv_apply_eq_pow _

end ShuktaAnalysis.Field.FrobeniusPairingEstimates
end
end
end

section
@[expose] public section

noncomputable section

open scoped NNReal

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IteratedFrobeniusPullback

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.FrobeniusPairingEstimates

variable {P : Nat.Primes} {M : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (j : ℕ)

theorem has_finite_degree {ξ : CompletedFamilyFiltration (primeClosureFrobeniusAction P) M} (hξ : ξ.HasFiniteFiltrationDegree) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).HasFiniteFiltrationDegree := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_iterate_preserves_finiteness (K := primeFieldAlgClosure P) (p := (P : ℕ)) j hξ

theorem evaluationFiber (ξ : CompletedFamilyFiltration (primeClosureFrobeniusAction P) M) (s : OnePoint (primeFieldAlgClosure P)) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).evaluationFiber s = ξ.evaluationFiber ((primeClosureFrobeniusAction P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_pull_evaluation_fiber (K := primeFieldAlgClosure P) (p := (P : ℕ)) j ξ s

theorem realization_norm_eq (ξ : CompletedFamilyFiltration (primeClosureFrobeniusAction P) M) : radialNorm ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) = radialNorm ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact radial_norm_frobenius_iterate (K := primeFieldAlgClosure P) (p := (P : ℕ)) j ξ

/-- Relates the cone pairing after iterated Frobenius to the original realization pairing. -/
theorem cone_pairing_iterate_frobenius (ξ : CompletedFamilyFiltration (primeClosureFrobeniusAction P) M) (y : M.F) :
    conePairing ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) y) = conePairing ξ (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_iterate_constant_pairing (K := primeFieldAlgClosure P) (p := (P : ℕ)) j ξ y

theorem level_pairing_eq_scaled_value (ξ : CompletedFamilyFiltration (primeClosureFrobeniusAction P) M) (s : OnePoint (primeFieldAlgClosure P)) (z : M.F) (r : ℝ≥0) :
    CompletedFamilyFiltration.asymptoticJetPairing s (r • z) ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * CompletedFamilyFiltration.asymptoticJetPairing ((primeClosureFrobeniusAction P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := frobenius_iterate_scaled_slope_pairing (K := primeFieldAlgClosure P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [frobenius_action_q_eq_prime] at h
  exact h

theorem forward_point_twist_zero : (primeClosureFrobeniusAction P).up j ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := frobenius_up_coe (K := primeFieldAlgClosure P) (p := (P : ℕ)) j (0 : primeFieldAlgClosure P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

/-- Computes the image of a point under the iterated Frobenius map. -/
theorem frobenius_up_point_eq (a : primeFieldAlgClosure P) :
    (primeClosureFrobeniusAction P).up j (a : OnePoint (primeFieldAlgClosure P)) = ((a ^ ((P : ℕ) ^ j) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_up_coe (K := primeFieldAlgClosure P) (p := (P : ℕ)) j a

theorem frobenius_up_infty : (primeClosureFrobeniusAction P).up j (OnePoint.infty : OnePoint (primeFieldAlgClosure P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_iterate_up_infty (K := primeFieldAlgClosure P) (p := (P : ℕ)) j

theorem degree_eq_iSup_approximation_degree {ξ : CompletedFamilyFiltration (primeClosureFrobeniusAction P) M} (hξ : ξ.HasFiniteFiltrationDegree) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).degreeDefect = (P : ℝ) ^ j * ξ.degreeDefect := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := frobenius_pull_degree_defect (K := primeFieldAlgClosure P) (p := (P : ℕ)) j hξ
  rw [frobenius_action_q_eq_prime] at h
  exact h

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IteratedFrobeniusPullback
end
end
end

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusSwapErrors

/-- The Frobenius square root error is bounded by nine times the inverse cube of T. -/
theorem frobenius_sqrt_error_le_nine_zpow {T β MatchesOrbitActivity k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hWitnessEstimate : β ≤ MatchesOrbitActivity) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * MatchesOrbitActivity * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / MatchesOrbitActivity ≤
      9 * T ^ (-3 : ℤ) := by
  have hTargetNonzero : 0 < T := by linarith
  have hSupportingCondition : 0 < MatchesOrbitActivity := by linarith
  have hStrictNondegeneracy : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hTargetNonzero
  have hTimeSizeComparison : T * y = 1 := mul_inv_cancel₀ hTargetNonzero.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have hProductExpansion : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have hExpandedTermIdentity : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have hFirstDerivedBound : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [hProductExpansion, hExpandedTermIdentity, hFirstDerivedBound]
  have hss : √T * √T = T := Real.mul_self_sqrt hTargetNonzero.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hSqrtTMulYMulSqrtTEqOne : √T * y * √T = 1 := by rw [mul_right_comm, hss, hTimeSizeComparison]
  have hSqrtTMulYNonneg : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs hSqrtTMulYNonneg
    linarith
  have hTorsionOrPointwiseSum : 2 * (k * MatchesOrbitActivity * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * MatchesOrbitActivity * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [hTorsionOrPointwiseSum, hTimeSizeComparison, one_pow, one_mul]
  have hYSixthPos : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * MatchesOrbitActivity * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * MatchesOrbitActivity * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * MatchesOrbitActivity * β * (4 * y ^ 6) ≤ (3 * MatchesOrbitActivity * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hSupportingCondition.le hYSixthPos.le) (sub_nonneg.2 hWitnessEstimate),
      mul_nonneg (mul_nonneg hSupportingCondition.le hYSixthPos.le) hStrictNondegeneracy]
  have h4 : √(2 * MatchesOrbitActivity * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * MatchesOrbitActivity * y ^ 3 := by
    calc _ ≤ √((3 * MatchesOrbitActivity * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * MatchesOrbitActivity * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * MatchesOrbitActivity * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / MatchesOrbitActivity ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ hSupportingCondition]; linarith
  have hTerminalRelation : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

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
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have hBetaLeTwiceEpsScale : β ≤ ε * (2 * integerWindowGridPoint) := (div_le_iff₀ (by positivity)).mp hε
  set x := integerWindowGridPoint⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr hTargetNonzero
  have hBoxShiftInvariance : integerWindowGridPoint * x = 1 := mul_inv_cancel₀ hTargetNonzero.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have hValUpperBound : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have hScaleCompareLongRatio : ∀ n : ℕ, 0 ≤ integerWindowGridPoint ^ n := fun n => pow_nonneg hTargetNonzero.le n
  have red : ∀ k m : ℕ, integerWindowGridPoint ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, hBoxShiftInvariance, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le hValUpperBound (Nat.succ_ne_zero m)).trans hx1
  have hPowGapDivHundred : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have hFirstDerivedBound : (integerWindowGridPoint ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hExpandedTermIdentity : (integerWindowGridPoint ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hProductExpansion : (integerWindowGridPoint ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hSPow20Factor : (integerWindowGridPoint ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have hNeg145EqInvPow : integerWindowGridPoint ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have hNeg31EqInvPow : integerWindowGridPoint ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [hFirstDerivedBound] at ho₂
  rw [hExpandedTermIdentity] at ho₁
  rw [hExpandedTermIdentity, hProductExpansion, hSPow20Factor] at hg
  rw [hNeg145EqInvPow] at hRealizationErrorLeInvPowFive
  rw [hSPow20Factor, hNeg31EqInvPow]
  have hSummationOrLowerBound : 1 ≤ integerWindowGridPoint ^ 3 := one_le_pow₀ (by linarith)
  have hPhiAddOneLeTwiceCube : baseSectionNormSq + 1 ≤ 2 * integerWindowGridPoint ^ 3 := by linarith
  have hA : t * realizationError ≤ 2 * ε * x ^ 141 :=
    calc t * realizationError ≤ (β * integerWindowGridPoint ^ 3) * x ^ 145 := mul_le_mul ht hRealizationErrorLeInvPowFive hApproxErrorNonneg (mul_nonneg hStrictNondegeneracy (hScaleCompareLongRatio 3))
      _ ≤ (ε * (2 * integerWindowGridPoint) * integerWindowGridPoint ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (hScaleCompareLongRatio 3)) (hxp 145)
      _ = 2 * ε * (integerWindowGridPoint ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * integerWindowGridPoint)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (integerWindowGridPoint ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * integerWindowGridPoint) * integerWindowGridPoint ^ 4 := hz.trans (mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (hScaleCompareLongRatio 4))
  have hEpsPhiLeEpsCube : ε * baseSectionNormSq ≤ ε * integerWindowGridPoint ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * baseSectionNormSq) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * baseSectionNormSq) ≤ (9 * x ^ 90) * (ε * (2 * integerWindowGridPoint) * integerWindowGridPoint ^ 4 + ε * integerWindowGridPoint ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg hNormNonneg (mul_nonneg hε0.le hDerivedQuantityNonneg))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (integerWindowGridPoint ^ 5 * x ^ (5 + 85)) + 9 * ε * (integerWindowGridPoint ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : scaledLowerSlope * realizationError ≤ 3 * β * x ^ 142 :=
    calc scaledLowerSlope * realizationError ≤ (3 * β * integerWindowGridPoint ^ 3) * x ^ 145 :=
        mul_le_mul hl hRealizationErrorLeInvPowFive hApproxErrorNonneg (mul_nonneg (mul_nonneg (by norm_num) hStrictNondegeneracy) (hScaleCompareLongRatio 3))
      _ = 3 * β * (integerWindowGridPoint ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * integerWindowGridPoint ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) hStrictNondegeneracy) (hxp 600))
      _ = 60 * β * (integerWindowGridPoint ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have hFiberwiseKeyValidity : β * (baseSectionNormSq + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (baseSectionNormSq + 1) * x ^ 240 ≤ β * (2 * integerWindowGridPoint ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhiAddOneLeTwiceCube hStrictNondegeneracy) (hxp 240)
      _ = 2 * β * (integerWindowGridPoint ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have hSpecializedComparison : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * integerWindowGridPoint ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (integerWindowGridPoint ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := hPowGapDivHundred 142 454
  have s2 := hPowGapDivHundred 142 94
  have hInstantiatedEstimate := hPowGapDivHundred 142 123
  simp only [Nat.reduceAdd] at s1 s2 hInstantiatedEstimate
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have hIntersectionComparison := mul_le_mul_of_nonneg_left s1 hStrictNondegeneracy
    have hComplementaryIdentity := mul_le_mul_of_nonneg_left s2 hStrictNondegeneracy
    have hDerivedCompatibility := mul_le_mul_of_nonneg_left hInstantiatedEstimate hStrictNondegeneracy
    linarith
  have hFirstErrorLeTwiceInvPow237 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (baseSectionNormSq + 1) * x ^ 240 ≤ (2 * integerWindowGridPoint ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right hPhiAddOneLeTwiceCube (hxp 240)
      _ = 2 * (integerWindowGridPoint ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have hScaleMulInvPow142 : integerWindowGridPoint * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have firstCoordinate : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left hFirstErrorLeTwiceInvPow237 (sq_nonneg ε)
  have hResidueModulusGeTwo : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have hUpperEstimate : ε * (β * x ^ 142) ≤ ε * (ε * (2 * integerWindowGridPoint) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLeTwiceEpsScale (hxp 142)) hε0.le
  have fourVertexTensor : ε * (ε * (2 * integerWindowGridPoint) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← hScaleMulInvPow142]; ring
  have hPairingComparisonFormula := hPowGapDivHundred 140 96
  have hPairingDecomposition := hPowGapDivHundred 140 0
  simp only [Nat.reduceAdd] at hPairingComparisonFormula hPairingDecomposition
  have hSizeEstimate := mul_le_mul_of_nonneg_left hPairingComparisonFormula (sq_nonneg ε)
  have hFourVertexResidualBound := mul_le_mul_of_nonneg_left hPairingDecomposition (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have hEpsSqMulInvPow140Nonneg : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have hTorsionOrPointwiseSum : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [firstCoordinate, hResidueModulusGeTwo, hUpperEstimate, fourVertexTensor, hSizeEstimate, hFourVertexResidualBound, hEpsSqMulInvPow140Nonneg]
  have hSqrtErrorPerTerm : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt hTorsionOrPointwiseSum
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : partnerNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc partnerNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * integerWindowGridPoint ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω hSqrtErrorPerTerm (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hScaleCompareLongRatio 3))
      _ = 10 * ε * (integerWindowGridPoint ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (hPowGapDivHundred 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (hPowGapDivHundred 31 567) hε0.le
  have hPairingAdditivityOrBound := mul_le_mul_of_nonneg_left (hPowGapDivHundred 31 53) hε0.le
  have hProductBudget := mul_le_mul_of_nonneg_left (hPowGapDivHundred 31 55) hε0.le
  have hScaledWidthOrWeightBound := mul_le_mul_of_nonneg_left (hPowGapDivHundred 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 hPairingAdditivityOrBound hProductBudget hScaledWidthOrWeightBound
  have hEpsMulInvPow31Nonneg : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusSwapErrors
end
end
end

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.RescaledSlopeBounds


/-- Multiplying the slope error by a factor at most T preserves the required inverse power bound. -/
theorem mul_slope_error_le_beta_zpow_neg140 {integerWindowGridPoint T β Q : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 0 < β) (hWeightNonnegative : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * integerWindowGridPoint ^ (-140 : ℤ) := by
  have hPositiveOrNonneg : 0 < integerWindowGridPoint := by linarith
  have h1 : (1 : ℝ) ≤ integerWindowGridPoint := by linarith
  have e1 : T ^ (-20 : ℤ) = (integerWindowGridPoint ^ 600)⁻¹ := by
    rw [hCorrespondenceTransfer, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : integerWindowGridPoint ^ (-140 : ℤ) = (integerWindowGridPoint ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ integerWindowGridPoint ^ 30 := hCorrespondenceTransfer ▸ hQ
  have hStrictThresholdCondition : (100 : ℝ) ≤ integerWindowGridPoint ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * integerWindowGridPoint ^ 140 ≤ integerWindowGridPoint ^ 600 := by
    have hs : integerWindowGridPoint ^ 600 = integerWindowGridPoint ^ 30 * integerWindowGridPoint ^ 140 * integerWindowGridPoint ^ 430 := by ring
    have hp : 0 < integerWindowGridPoint ^ 140 := by positivity
    have hp2 : 0 < integerWindowGridPoint ^ 30 * integerWindowGridPoint ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (integerWindowGridPoint ^ 600)⁻¹) = β * (20 * Q / integerWindowGridPoint ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- The norm error at the enlarged scale decays at least as the inverse 200th power of the base scale. -/
theorem add_one_mul_T_neg8_le_scale_neg200 {integerWindowGridPoint T x : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ integerWindowGridPoint ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ integerWindowGridPoint ^ (-200 : ℤ) := by
  have hPositiveOrNonneg : 0 < integerWindowGridPoint := by linarith
  have h1 : (1 : ℝ) ≤ integerWindowGridPoint := by linarith
  have e1 : T ^ (-8 : ℤ) = (integerWindowGridPoint ^ 240)⁻¹ := by
    rw [hCorrespondenceTransfer, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : integerWindowGridPoint ^ (-200 : ℤ) = (integerWindowGridPoint ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ integerWindowGridPoint ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ integerWindowGridPoint ^ 3 := by
    have hTerminalRelation : integerWindowGridPoint ^ 6 = (integerWindowGridPoint ^ 3) ^ 2 := by ring
    nlinarith
  have hStrictThresholdCondition : (100 : ℝ) ≤ integerWindowGridPoint ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * integerWindowGridPoint ^ 200 ≤ integerWindowGridPoint ^ 240 := by
    have hs : integerWindowGridPoint ^ 240 = integerWindowGridPoint ^ 3 * integerWindowGridPoint ^ 200 * integerWindowGridPoint ^ 37 := by ring
    have hp : 0 < integerWindowGridPoint ^ 200 := by positivity
    have hp2 : 0 < integerWindowGridPoint ^ 3 * integerWindowGridPoint ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

/-- The scaled lower slope times the approximation error is bounded by beta times the inverse 140th power. -/
theorem scaled_lo_mul_error_le_beta_zpow {integerWindowGridPoint T β tripleWindowVariable x : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 0 < β) (hFiniteProbeScaleSign : 0 ≤ tripleWindowVariable)
    (hLocalRealizationWitness : tripleWindowVariable ≤ β * integerWindowGridPoint ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ integerWindowGridPoint ^ 6) :
    integerWindowGridPoint ^ (-40 : ℤ) * tripleWindowVariable * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * integerWindowGridPoint ^ (-140 : ℤ) := by
  have hPositiveOrNonneg : 0 < integerWindowGridPoint := by linarith
  have h1 : (1 : ℝ) ≤ integerWindowGridPoint := by linarith
  have hn := add_one_mul_T_neg8_le_scale_neg200 hT hCorrespondenceTransfer hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [hCorrespondenceTransfer]; positivity
    positivity
  have hSPow40Split : integerWindowGridPoint ^ (-40 : ℤ) = (integerWindowGridPoint ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have hNeg200EqPowInv : integerWindowGridPoint ^ (-200 : ℤ) = (integerWindowGridPoint ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have hNeg140EqPowInv : integerWindowGridPoint ^ (-140 : ℤ) = (integerWindowGridPoint ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [hNeg200EqPowInv] at hn
  rw [hSPow40Split, hNeg140EqPowInv]
  calc (integerWindowGridPoint ^ 40)⁻¹ * tripleWindowVariable * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (integerWindowGridPoint ^ 40)⁻¹ * (β * integerWindowGridPoint ^ 2) * (integerWindowGridPoint ^ 200)⁻¹ := by gcongr
    _ = β * (integerWindowGridPoint ^ 238)⁻¹ := by field_simp
    _ ≤ β * (integerWindowGridPoint ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem log_one_add_le_sq_of_pow62 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hTargetNonzero : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have hWidthLowerBound : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) hWidthLowerBound
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hTargetNonzero
    _ ≤ T ^ 2 := by nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.RescaledSlopeBounds
end
end
end

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ThirtiethPowerBounds

theorem hundred_le_scale {comparisonBase : ℝ} (hT : 100 ≤ comparisonBase) : 100 ≤ comparisonBase ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem zpow_le_div_hundred_of_succ_le {comparisonBase : ℝ} (hT : 100 ≤ comparisonBase) {a b : ℤ} (hab : a + 1 ≤ b) : comparisonBase ^ a ≤ comparisonBase ^ b / 100 := by
  have h0 : 0 < comparisonBase := by linarith
  have h1 : comparisonBase ^ a = comparisonBase ^ b * comparisonBase ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : comparisonBase ^ (a - b) ≤ comparisonBase ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : comparisonBase ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ comparisonBase ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem zpow_thirtieth_power (comparisonBase : ℝ) (n : ℤ) : (comparisonBase ^ 30) ^ n = comparisonBase ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

/-- Bounds the rescaled norm error by the inverse 200th power of the original scale. -/
theorem add_one_mul_pow30_neg8_le_zpow_neg200 {comparisonBase x : ℝ} (hT : 100 ≤ comparisonBase) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ comparisonBase ^ 6) :
    (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) ≤ comparisonBase ^ (-200 : ℤ) := by
  have h0 : 0 < comparisonBase := by linarith
  have hx3 : x ≤ comparisonBase ^ 3 := by
    by_contra h
    push_neg at h
    have : (comparisonBase ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ comparisonBase ^ (4 : ℤ) := by
    have e : comparisonBase ^ 4 = comparisonBase ^ 3 * comparisonBase := pow_succ comparisonBase 3
    have hFirstComponentRelation : 1 ≤ comparisonBase ^ 3 := one_le_pow₀ (by linarith)
    have : comparisonBase ^ 3 + 1 ≤ comparisonBase ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ comparisonBase ^ (4 : ℕ) by linarith)
  rw [zpow_thirtieth_power]
  have h5 : comparisonBase ^ (4 : ℤ) * comparisonBase ^ (30 * -8 : ℤ) = comparisonBase ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have hTerminalRelation := zpow_le_div_hundred_of_succ_le hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ comparisonBase ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have hPositiveMargin : 0 ≤ comparisonBase ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

/-- The slope error at the thirtieth power scale satisfies the required inverse power estimate. -/
theorem slope_error_pow30_le_beta_zpow_neg140 {comparisonBase β : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 0 ≤ β) :
    20 * β * (comparisonBase ^ 30) ^ (-20 : ℤ) ≤ β * comparisonBase ^ (-140 : ℤ) := by
  have h0 : 0 < comparisonBase := by linarith
  rw [zpow_thirtieth_power, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := zpow_le_div_hundred_of_succ_le hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ comparisonBase ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

/-- Bounds the weighted norm error at the thirtieth power scale by beta times the inverse 140th power. -/
theorem mul_add_one_decay_le_beta_zpow_neg140 {comparisonBase β t x : ℝ} (hT : 100 ≤ comparisonBase) (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ comparisonBase ^ 6) : t * (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) ≤ β * comparisonBase ^ (-140 : ℤ) := by
  have h0 : 0 < comparisonBase := by linarith
  have h1 := add_one_mul_pow30_neg8_le_zpow_neg200 hT hx0 hx
  have h2 := zpow_le_div_hundred_of_succ_le hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ comparisonBase ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * comparisonBase ^ (-140 : ℤ) := by nlinarith

theorem zpow_neg40_mul_lo_le_beta {comparisonBase β tripleWindowVariable : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 0 ≤ β) (hFiniteProbeScaleSign : 0 ≤ tripleWindowVariable)
    (hLocalRealizationWitness : tripleWindowVariable ≤ β * comparisonBase ^ 2) : comparisonBase ^ (-40 : ℤ) * tripleWindowVariable ≤ β := by
  have h0 : 0 < comparisonBase := by linarith
  have h1 : comparisonBase ^ (-40 : ℤ) * comparisonBase ^ (2 : ℤ) = comparisonBase ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : comparisonBase ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ comparisonBase ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (comparisonBase ^ (2 : ℤ)) = comparisonBase ^ 2 := by norm_cast
  calc comparisonBase ^ (-40 : ℤ) * tripleWindowVariable ≤ comparisonBase ^ (-40 : ℤ) * (β * comparisonBase ^ 2) := mul_le_mul_of_nonneg_left hLocalRealizationWitness h3
    _ = β * (comparisonBase ^ (-40 : ℤ) * comparisonBase ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem log_one_add_le_sq_of_le_pow62 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hTargetNonzero : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTargetNonzero
  push_cast at h2
  nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ThirtiethPowerBounds
end
end
end

section
@[expose] public section

noncomputable section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.EqualTwistSwapErrors

set_option maxHeartbeats 800000 in
/-- The combined error in the equal twist pairing estimate is bounded by epsilon times the inverse thirty-first power. -/
theorem same_twist_swap_error_le_eps_zpow {comparisonBase T β MatchesOrbitActivity k ε t lo realizationError ny hPartitionComparison partnerNorm Or : ℝ} (hT : 100 ≤ comparisonBase) (hScaleErrorComparison : T = comparisonBase ^ 30)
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
  have hNormScaleNonneg : 0 < MatchesOrbitActivity := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := comparisonBase⁻¹ with statusFlagWeight
  have hComponentIdentity : 0 < v := inv_pos.mpr hu
  have huv : comparisonBase * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [statusFlagWeight, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, comparisonBase ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have hMultiplicativeComparison : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one hComponentIdentity.le (by linarith) h
  have hz : ∀ n : ℕ, comparisonBase ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, statusFlagWeight, inv_pow]
  have hNegPowTEqInvPowThirtyMul : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [hScaleErrorComparison, zpow_neg, zpow_natCast, ← pow_mul, statusFlagWeight, inv_pow]
  have hLargeTimeBound : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, hNegPowTEqInvPowThirtyMul]
  have hTPow9Bound : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, hNegPowTEqInvPowThirtyMul]
  have hScaleGeTenPowTwenty : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, hNegPowTEqInvPowThirtyMul]
  have h31 : comparisonBase ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have hApproxErrorLeInvPow145 : realizationError ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at hRealizationErrorLeInvPowFive
    exact hRealizationErrorLeInvPowFive
  have hTermwiseComparison : T ^ 2 = comparisonBase ^ 60 := by rw [hScaleErrorComparison]; ring
  have hScaleComparisonBound : √T = comparisonBase ^ 15 := by
    rw [hScaleErrorComparison, show comparisonBase ^ 30 = (comparisonBase ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hTermwiseComparison, hTPow9Bound, hLargeTimeBound, hScaleComparisonBound] at hOr
  rw [hScaleGeTenPowTwenty, hTPow9Bound, hLargeTimeBound, h31]
  have hLeOfNonnegSqLeSq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ comparisonBase ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ comparisonBase ^ 3 := hLeOfNonnegSqLeSq _ _ hy0 (by positivity) (by nlinarith)
  have hLineNormSq : hPartitionComparison ≤ comparisonBase := hLeOfNonnegSqLeSq _ _ hF0 hu.le (by nlinarith)
  have hPartnerNormLeTwiceCube : partnerNorm ≤ 2 * comparisonBase ^ 3 := hLeOfNonnegSqLeSq _ _ hPartnerWeightNonneg (by positivity) (by nlinarith)
  have hNormYAddOneLeTwiceCube : ny + 1 ≤ 2 * comparisonBase ^ 3 := by linarith
  have hBetaLeTwiceEpsScale : β ≤ 2 * ε * comparisonBase := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * comparisonBase)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * comparisonBase ^ 4 := by
    calc t ≤ β * comparisonBase ^ 3 := ht
      _ ≤ (2 * ε * comparisonBase) * comparisonBase ^ 3 := by gcongr
      _ = 2 * ε * comparisonBase ^ 4 := by ring
  have hW : comparisonBase ^ 60 * (6 * (4 * v ^ 270) * comparisonBase ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : comparisonBase ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : comparisonBase ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have hResidualInInvPowers : Or = k * MatchesOrbitActivity * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * MatchesOrbitActivity * β) * hW
  have hResidualFactorLeInvPow180 : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := hMultiplicativeComparison 180 195 (by norm_num); linarith
  have hPowLeAvailableWidth : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ MatchesOrbitActivity * (25 * v ^ 180) := mul_le_mul hWitnessEstimate hResidualFactorLeInvPow180 hPowLeAvailableWidth hNormScaleNonneg.le
  have hConstantInputLowerScaleLimit : Or / (k * MatchesOrbitActivity) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h hNormScaleNonneg), hResidualInInvPowers]
      have := mul_le_mul_of_nonneg_left hResidualFactorLeInvPow180 (mul_nonneg (mul_nonneg h.le hNormScaleNonneg.le) hβ.le)
      linarith
  have hCombinedLookupBound : β * Or / (k * MatchesOrbitActivity ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos hNormScaleNonneg 2)), hResidualInInvPowers]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le hNormScaleNonneg.le) hβ.le)
      linarith
  have hDerivedScaleBound : √(2 * Or / k) / MatchesOrbitActivity ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ hNormScaleNonneg]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * MatchesOrbitActivity) ^ 2 := by
        rw [div_le_iff₀ h, hResidualInInvPowers]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) hNormScaleNonneg.le)
        have : 0 ≤ k * MatchesOrbitActivity ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * MatchesOrbitActivity) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * MatchesOrbitActivity := Real.sqrt_sq (by positivity)
  have hExpLogEquality : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * comparisonBase) * v ^ 600 := by gcongr
      _ = 40 * ε * (comparisonBase ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 599 (by norm_num)) (by linarith)
  have hSecondWitness : Or / (k * MatchesOrbitActivity) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * MatchesOrbitActivity) ≤ 25 * β * v ^ 180 := hConstantInputLowerScaleLimit
      _ ≤ 25 * (2 * ε * comparisonBase) * v ^ 180 := by gcongr
      _ = 50 * ε * (comparisonBase ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 179 (by norm_num)) (by linarith)
  have hCancelScalar : lo * realizationError ≤ 2 * ε * v ^ 85 := by
    calc lo * realizationError ≤ (β * comparisonBase ^ 3) * v ^ 145 := mul_le_mul hlo hApproxErrorLeInvPow145 hApproxErrorNonneg (by positivity)
      _ ≤ ((2 * ε * comparisonBase) * comparisonBase ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (comparisonBase ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 141 (by norm_num)) (by linarith)
  have hDualPairEq : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * comparisonBase) * (2 * comparisonBase ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (comparisonBase ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 236 (by norm_num)) (by linarith)
  have hRegroupedProduct : β * Or / (k * MatchesOrbitActivity ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * MatchesOrbitActivity ^ 2) ≤ 25 * β * v ^ 180 := hCombinedLookupBound
      _ ≤ 25 * (2 * ε * comparisonBase) * v ^ 180 := by gcongr
      _ = 50 * ε * (comparisonBase ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity ≤ 12 * v ^ 90 := by
    have := hMultiplicativeComparison 90 270 (by norm_num); linarith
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
  have hI : 20 * β * v ^ 600 + Or / (k * MatchesOrbitActivity) + lo * realizationError + β * (ny + 1) * v ^ 240 + β * Or / (k * MatchesOrbitActivity ^ 2) +
      t * hPartitionComparison * (4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have hFirstComplementApprox : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hComponentIdentity.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * MatchesOrbitActivity) + lo * realizationError +
      β * (ny + 1) * v ^ 240 + β * Or / (k * MatchesOrbitActivity ^ 2) + t * hPartitionComparison * (4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have hWeightedSwapSqrtLe : partnerNorm * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * MatchesOrbitActivity) + lo * realizationError +
      β * (ny + 1) * v ^ 240 + β * Or / (k * MatchesOrbitActivity ^ 2) + t * hPartitionComparison * (4 * v ^ 270 + √(2 * Or / k) / MatchesOrbitActivity))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * comparisonBase ^ 3) * (ε * v ^ 41) := mul_le_mul hPartnerNormLeTwiceCube hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (comparisonBase ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * realizationError ≤ 2 * ε * v ^ 85 := by
    calc t * realizationError ≤ (2 * ε * comparisonBase ^ 4) * v ^ 145 := mul_le_mul ht' hApproxErrorLeInvPow145 hApproxErrorNonneg (by positivity)
      _ = 2 * ε * (comparisonBase ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 141 (by norm_num)) (by linarith)
  have hLinearNormErrorLe : 4 * v ^ 270 * (t * hPartitionComparison + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : comparisonBase ^ 3 ≤ comparisonBase ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * hPartitionComparison + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * comparisonBase ^ 4) * comparisonBase + ε * comparisonBase ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (comparisonBase ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (hMultiplicativeComparison 85 265 (by norm_num)) (by linarith)
  have hInvPow85LeInvPow38 : v ^ 85 ≤ v ^ 38 := hMultiplicativeComparison 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := hMultiplicativeComparison 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left hInvPow85LeInvPow38 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.EqualTwistSwapErrors
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The enlarged scale preserves the underlying grid data and satisfies the prescribed power, error and capacity inequalities. -/
def IsPowerScaleExtension (w : ShuktaAnalyticData L) (c₁ k : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (sc' : DigitApproximationScales) : Prop :=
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
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

open Classical in
/-- The prime local point family obtained by embedding the given points on a finite support and zero elsewhere. -/
def localFamilyOfFinset (Ps : Finset (LiftedFiltration L)) (x : LiftedFiltration L → h.W.M.F) : h.PrimeLocalPointFamily where
  supp := Ps
  n := fun p => (h.toPlaceEmbedding p).centeredFiltrationLift (if p ∈ Ps then x p else 0)
  integerMatrixDegreeDefect := fun p => ((h.toPlaceEmbedding p).centered_lift_metric_and_slope _ 0).2.1

theorem local_family_of_finset_supp (Ps : Finset (LiftedFiltration L)) (x : LiftedFiltration L → h.W.M.F) : (localFamilyOfFinset Ps x).supp = Ps := rfl

theorem local_family_of_finset_apply_of_mem {Ps : Finset (LiftedFiltration L)} (x : LiftedFiltration L → h.W.M.F) {p : LiftedFiltration L} (hp : p ∈ Ps) :
    (localFamilyOfFinset Ps x).n p = (h.toPlaceEmbedding p).centeredFiltrationLift (x p) := by
  simp [localFamilyOfFinset, hp]

/-- Bounds the size of a finitely supported local point family by the weighted sum of its radial norm bounds. -/
theorem local_family_size_le_weighted_sum {Ps : Finset (LiftedFiltration L)} (x : LiftedFiltration L → h.W.M.F) (M : LiftedFiltration L → ℝ)
    (hM : ∀ p ∈ Ps, radialNorm (x p).centerBySlopeMoment ≤ M p) : h.weightedLocalPointDistance (localFamilyOfFinset Ps x) ≤ ∑ p ∈ Ps, h.normalizedPrimeLogWeight p * M p := by
  unfold NumberFieldLocalShuktaData.weightedLocalPointDistance
  rw [local_family_of_finset_supp]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [local_family_of_finset_apply_of_mem x hp, (h.toPlaceEmbedding p).dist_centered_lift_origin]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

section Digits
variable {D : Type} [Fintype D]

def lowerFrameTruncation (componentModulus : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : modularBasisCoordinates D componentModulus := fun j => (((x j).val : ℕ) : ZMod componentModulus)

/-- The coordinatewise quotient by the prefix modulus reduced modulo the tail radix. -/
def tailDigits (componentModulus v' : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : D → ZMod v' := fun j => (((x j).val / componentModulus : ℕ) : ZMod v')

/-- The middle digit block obtained by removing the lower radix after reduction modulo the first two radices. -/
def middleDigits (m0 M : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : modularBasisCoordinates D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

/-- The pair of digit blocks above and below the selected middle block of modular coordinates. -/
def outerDigits (m0 M v : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : (D → ZMod v) × modularBasisCoordinates D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

/-- The outer digits retained after reducing the modular coordinates to the component modulus. -/
def truncatedOuterDigits (m0 M v₁ componentModulus : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) : (D → ZMod v₁) × modularBasisCoordinates D m0 :=
  (fun j => ((((lowerFrameTruncation componentModulus x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- The basis vector contributed by the upper and lower digit blocks outside the middle block. -/
def outerDigitShift (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × modularBasisCoordinates D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

/-- The basis vector reconstructed from the lower digits and the upper digits reduced modulo the inner radix. -/
def truncatedOuterShift (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × modularBasisCoordinates D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace ModularSampleArithmetic

/-- Splitting coordinates into prefix and quotient digits gives a bijection for a factored modulus. -/
theorem bijective_prefix_tail_digits (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (componentModulus v' : ℕ) [NeZero q] [NeZero componentModulus] [NeZero v']
    (hq : q = componentModulus * v') : Function.Bijective (fun x : modularBasisCoordinates D q => (lowerFrameTruncation componentModulus x, tailDigits componentModulus v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hShiftDataOrModulusBound : 0 < componentModulus := Nat.pos_of_ne_zero (NeZero.ne componentModulus)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod componentModulus) = (((y j).val : ℕ) : ZMod componentModulus) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / componentModulus : ℕ) : ZMod v') = (((y j).val / componentModulus : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := nat_mod_eq_of_zmod_cast_eq h1
    have e2 := nat_mod_eq_of_zmod_cast_eq h2
    have hl : ∀ z : ZMod q, z.val < componentModulus * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (div_lt_of_lt_mul_right hShiftDataOrModulusBound (hl (x j))),
      Nat.mod_eq_of_lt (div_lt_of_lt_mul_right hShiftDataOrModulusBound (hl (y j)))] at e2
    exact nat_eq_of_mod_and_div_eq e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

/-- The decomposition into middle and outer modular digit blocks is bijective. -/
theorem bijective_middle_outer_digits (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : modularBasisCoordinates D q => (middleDigits m0 M x, outerDigits m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hSampleInhabitation : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => div_lt_of_lt_mul_right hm0 (Nat.mod_lt a hSampleInhabitation)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => div_lt_of_lt_mul_right hSampleInhabitation (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := nat_mod_eq_of_zmod_cast_eq h1
    have e2 := nat_mod_eq_of_zmod_cast_eq h2
    have hFirstDerivedBound := nat_mod_eq_of_zmod_cast_eq h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine nat_eq_of_mod_and_div_eq (k := m0 * M) (nat_eq_of_mod_and_div_eq (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact hFirstDerivedBound
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

/-- The decomposition into middle, truncated outer and tail digit blocks is bijective. -/
theorem bijective_middle_truncated_outer_tail (D : Type) [Fintype D] [DecidableEq D] {q componentModulus : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero componentModulus]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') :
    Function.Bijective (fun x : modularBasisCoordinates D q => (middleDigits m0 M x, truncatedOuterDigits m0 M v₁ componentModulus x, tailDigits componentModulus v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hSampleInhabitation : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hShiftDataOrModulusBound : 0 < m0 * M * v₁ := Nat.mul_pos hSampleInhabitation (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => div_lt_of_lt_mul_right hm0 (Nat.mod_lt a hSampleInhabitation)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => div_lt_of_lt_mul_right hSampleInhabitation (Nat.mod_lt a hShiftDataOrModulusBound)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    div_lt_of_lt_mul_right hShiftDataOrModulusBound (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := nat_mod_eq_of_zmod_cast_eq h1
    have e2 := nat_mod_eq_of_zmod_cast_eq h2
    have hFirstDerivedBound := nat_mod_eq_of_zmod_cast_eq h3
    have hSecondDerivedBound := nat_mod_eq_of_zmod_cast_eq h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at hSecondDerivedBound
    have hDerivedBoundOrVanishing : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have hSecondComparisonInequality : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have hOutputRelation : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine nat_eq_of_mod_and_div_eq (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ hDerivedBoundOrVanishing, Nat.mod_mod_of_dvd _ hDerivedBoundOrVanishing]
      exact hFirstDerivedBound
    have hBasisOrProductIdentity : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine nat_eq_of_mod_and_div_eq (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ hSecondComparisonInequality, Nat.mod_mod_of_dvd _ hSecondComparisonInequality]
      exact hOutputRelation
    exact nat_eq_of_mod_and_div_eq hBasisOrProductIdentity hSecondDerivedBound
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end ModularSampleArithmetic

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' componentModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero componentModulus] [NeZero q]

/-- The full outer digits induce the same equivalence relation as the truncated outer digits together with the tail. -/
theorem ker_outer_digits_eq_ker_split_outer (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') :
    Setoid.ker (outerDigits m0 M (v₁ * v') : modularBasisCoordinates D q → _) =
      Setoid.ker (fun x : modularBasisCoordinates D q => (truncatedOuterDigits m0 M v₁ componentModulus x, tailDigits componentModulus v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hSampleInhabitation : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hShiftDataOrModulusBound : 0 < m0 * M * v₁ := Nat.mul_pos hSampleInhabitation (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      ModularSampleArithmetic.div_lt_of_lt_mul_right hSampleInhabitation (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact ModularSampleArithmetic.div_lt_of_lt_mul_right hShiftDataOrModulusBound hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ModularSampleArithmetic.nat_eq_of_mod_and_div_eq h.1 h.2⟩
  have slotPayload : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (slotPayload (x j)) (slotPayload (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (slotPayload (x j)) (slotPayload (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (slotPayload (x j)) (slotPayload (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

/-- The prefix and tail digits of a uniform modular sample are jointly uniform. -/
theorem uniform_prefix_tail_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω => lowerFrameTruncation componentModulus (X ω)) (fun ω => tailDigits componentModulus v' (X ω))) := by
  exact ModularSampleArithmetic.locally_uniform_comp_bijective hX (ModularSampleArithmetic.bijective_prefix_tail_digits D componentModulus v' hq)

/-- The middle and outer digit blocks of a uniform modular sample are jointly uniform. -/
theorem uniform_middle_outer_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω => middleDigits m0 M (X ω)) (fun ω => outerDigits m0 M (v₁ * v') (X ω))) := by
  exact ModularSampleArithmetic.locally_uniform_comp_bijective hX (ModularSampleArithmetic.bijective_middle_outer_digits D m0 M (v₁ * v') (by rw [hq, hA]; ring))

/-- The middle and truncated outer digits of a uniform sample are jointly uniform. -/
theorem uniform_middle_truncated_outer_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω => middleDigits m0 M (X ω)) (fun ω => truncatedOuterDigits m0 M v₁ componentModulus (X ω))) := by
  have h3 := ModularSampleArithmetic.locally_uniform_comp_bijective hX (ModularSampleArithmetic.bijective_middle_truncated_outer_tail D m0 M v₁ v' hA hq)
  exact DigitProbabilityLemmas.locally_uniform_fst_of_pair (ModularSampleArithmetic.locally_uniform_comp_bijective h3 (Equiv.prodAssoc _ _ _).symm.bijective)

/-- The middle digits, truncated outer digits and tail digits of a uniform sample are jointly uniform. -/
theorem uniform_middle_truncated_outer_tail (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (fun ω => (middleDigits m0 M (X ω), truncatedOuterDigits m0 M v₁ componentModulus (X ω), tailDigits componentModulus v' (X ω))) := by
  exact ModularSampleArithmetic.locally_uniform_comp_bijective hX (ModularSampleArithmetic.bijective_middle_truncated_outer_tail D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

/-- Decomposes the lifted vector into the scaled middle digits and the shift contributed by the outer digits. -/
theorem lift_eq_mul_middle_add_outer_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + outerDigitShift b m0 M (outerDigits m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hSampleInhabitation : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold liftModularBasisVector outerDigitShift
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (middleDigits m0 M x j).val +
      (((outerDigits m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((outerDigits m0 M (v₁ * v') x).2 j).val) := by
    simp only [middleDigits, outerDigits, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (ModularSampleArithmetic.div_lt_of_lt_mul_right hm0 (Nat.mod_lt _ hSampleInhabitation)),
      Nat.mod_eq_of_lt (ModularSampleArithmetic.div_lt_of_lt_mul_right hSampleInhabitation (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact ModularSampleArithmetic.mixed_radix_nat_decomposition m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- Expresses the lifted prefix using the middle digits and the truncated shift of the full outer digits. -/
theorem lift_prefix_eq_middle_add_cut_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b (lowerFrameTruncation componentModulus x) = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + truncatedOuterShift b m0 M v₁ (outerDigits m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hSampleInhabitation : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold liftModularBasisVector truncatedOuterShift
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (lowerFrameTruncation (m0 * M * v₁) x j).val = m0 * (middleDigits m0 M x j).val +
      (((outerDigits m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((outerDigits m0 M (v₁ * v') x).2 j).val) := by
    simp only [lowerFrameTruncation, middleDigits, outerDigits, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (ModularSampleArithmetic.div_lt_of_lt_mul_right hm0 (Nat.mod_lt _ hSampleInhabitation)),
      Nat.mod_eq_of_lt (ModularSampleArithmetic.div_lt_of_lt_mul_right hSampleInhabitation (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact ModularSampleArithmetic.mixed_radix_mod_decomposition m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- Decomposes the lifted prefix into the scaled middle digits and the shift from its truncated outer digits. -/
theorem lift_prefix_eq_middle_add_outer_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b (lowerFrameTruncation componentModulus x) = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + outerDigitShift b m0 M (truncatedOuterDigits m0 M v₁ componentModulus x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hSampleInhabitation : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hShiftDataOrModulusBound : 0 < m0 * M * v₁ := Nat.mul_pos hSampleInhabitation (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold liftModularBasisVector outerDigitShift
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (lowerFrameTruncation (m0 * M * v₁) x j).val = m0 * (middleDigits m0 M x j).val +
      (((truncatedOuterDigits m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((truncatedOuterDigits m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [lowerFrameTruncation, middleDigits, truncatedOuterDigits, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (ModularSampleArithmetic.div_lt_of_lt_mul_right hm0 (Nat.mod_lt _ hSampleInhabitation)),
      Nat.mod_eq_of_lt (ModularSampleArithmetic.div_lt_of_lt_mul_right hSampleInhabitation (Nat.mod_lt _ hShiftDataOrModulusBound))]
    have h := ModularSampleArithmetic.mixed_radix_nat_decomposition m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section FieldCoordinateModule
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' componentModulus : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (componentModulus k)]
  [NeZero q]

/-- Splitting each coordinate into prefix and tail digits preserves joint uniformity of the indexed family. -/
theorem uniform_pi_prefix_tail_digits (hA : ∀ k, componentModulus k = m0 * M k * v₁) (hq : ∀ k, q = componentModulus k * v' k) {X : ι → DigitSampleSpace → modularBasisCoordinates D q}
    (hX : IsLocallyUniform (fun ω k => X k ω)) :
    IsLocallyUniform (fun ω (k : ι) => ((lowerFrameTruncation (componentModulus k) (X k ω), tailDigits (componentModulus k) (v' k) (X k ω)) :
      modularBasisCoordinates D (componentModulus k) × (D → ZMod (v' k)))) := by
  exact ModularSampleArithmetic.locally_uniform_comp_bijective hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (ModularSampleArithmetic.bijective_prefix_tail_digits D (componentModulus k) (v' k) (hq k))).bijective

/-- Splitting each sample into middle and outer digit blocks preserves joint uniformity across the family. -/
theorem uniform_pi_middle_outer_digits (hA : ∀ k, componentModulus k = m0 * M k * v₁) (hq : ∀ k, q = componentModulus k * v' k) {X : ι → DigitSampleSpace → modularBasisCoordinates D q}
    (hX : IsLocallyUniform (fun ω k => X k ω)) :
    IsLocallyUniform (fun ω (k : ι) => ((middleDigits m0 (M k) (X k ω), outerDigits m0 (M k) (v₁ * v' k) (X k ω)) :
      modularBasisCoordinates D (M k) × ((D → ZMod (v₁ * v' k)) × modularBasisCoordinates D m0))) := by
  exact ModularSampleArithmetic.locally_uniform_comp_bijective hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (ModularSampleArithmetic.bijective_middle_outer_digits D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end FieldCoordinateModule

end ShuktaAnalysis.Field
end
end
end
