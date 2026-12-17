module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ERH.NumberFieldTransfer.RoundedFrobeniusModuli
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

private theorem digit_val_div_lt {s n m : ℕ} [NeZero n] (h : n = s * m) (x : ZMod n) :
    x.val / s < m := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_dvd_of_pos ⟨m, h⟩ (Nat.pos_of_neZero n)), mul_comm, ← h]
  exact x.val_lt

private theorem eq_of_radix_digits {s n m : ℕ} [NeZero n] (h : n = s * m) {x y : ZMod n}
    (hl : x.val % s = y.val % s) (hh : ((x.val / s : ℕ) : ZMod m) = ((y.val / s : ℕ) : ZMod m)) :
    x = y := ZMod.val_injective _ <| ModularSampleArithmetic.nat_eq_of_mod_and_div_eq hl (by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (digit_val_div_lt h x),
      Nat.mod_eq_of_lt (digit_val_div_lt h y)] at hh)

private theorem radix_residue_val_eq {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s))
    (j : D) : (randomizedRadixResidue s x r j).val = (x j).val % s + s * (r j).val := by
  apply ZMod.val_natCast_of_lt
  nlinarith [Nat.mul_div_cancel' hs₁, (r j).val_lt,
    Nat.mod_lt (x j).val (Nat.pos_of_dvd_of_pos hs₁ (Nat.pos_of_neZero _))]

theorem radix_residue_val_mod_eq {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : modularBasisCoordinates D N) (r : modularBasisCoordinates D (N₁ / s)) (j : D) :
    (randomizedRadixResidue s x r j).val % s = (x j).val % s := by
  simp only [randomizedRadixResidue, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- The randomized radix split is jointly uniform and preserves independence from any variable independent of its inputs. -/
theorem randomized_radix_split_uniform_indep {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)} (hL : IsLocallyUniform L)
    (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) {Θ : Type} {W : DigitSampleSpace → Θ} (hW : Indep (commonRefinement L R₁) W) :
    IsLocallyUniform (commonRefinement (fun ω ↦ randomizedRadixResidue s (L ω) (R₁ ω)) fun ω ↦ randomizedRadixQuotient s (L ω) (R₁ ω)) ∧
      Indep (commonRefinement (fun ω ↦ randomizedRadixResidue s (L ω) (R₁ ω)) fun ω ↦ randomizedRadixQuotient s (L ω) (R₁ ω)) W := by
  let f (p : modularBasisCoordinates D N × modularBasisCoordinates D (N₁ / s)) :=
    (randomizedRadixResidue s p.1 p.2, randomizedRadixQuotient s p.1 p.2)
  have hj : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨x, r⟩ ⟨y, t⟩ h
      have key (j : D) : x j = y j ∧ r j = t j := by
        have e := congrArg (fun p ↦ (p.1 j).val) h
        simp only [f, radix_residue_val_eq hs₁] at e
        have em : (x j).val % s = (y j).val % s := by
          simpa only [f, radix_residue_val_mod_eq hs hs₁] using congrArg (fun p ↦ (p.1 j).val % s) h
        have er : r j = t j := by
          apply ZMod.val_injective
          rw [em] at e
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hs (Nat.pos_of_neZero _)) (Nat.add_left_cancel e)
        have hq := congrArg (fun p ↦ p.2 j) h
        simp only [f, randomizedRadixQuotient, er, sub_left_inj] at hq
        exact ⟨eq_of_radix_digits (Nat.mul_div_cancel' hs).symm em hq, er⟩
      exact Prod.ext (funext fun j ↦ (key j).1) (funext fun j ↦ (key j).2)
    · have key : N * (N₁ / s) = N₁ * (N / s) := by
        rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, key]
  refine ⟨ModularSampleArithmetic.locally_uniform_comp_bijective
    (locally_uniform_pair_iff.mpr ⟨hL, hR, hOriginalAndRadixNoiseIndep⟩)
    hj, ?_⟩
  exact hW.mono (DigitProbabilityLemmas.determined_by_of_comp _ f) (DigitProbabilityLemmas.determined_by_refl _)

open Finset in
private theorem event_prob_le_sum_bound {P : DigitSampleSpace → Prop} {A : D → DigitSampleSpace → Prop}
    {B : ℝ} (hP : ∀ ω, P ω → ∃ j, A j ω)
    (hA : ∀ j, uniformEventProb (A j) ≤ B) : uniformEventProb P ≤ Fintype.card D * B := (DigitProbability.uniform_event_prob_mono hP).trans
    ((ModularCarryProb.uniformEventProb_exists_le_sum A).trans (by simpa using sum_le_sum (s := univ) (fun j _ ↦ hA j)))

/-- The probability that the two randomized radix components fail to recombine as integral lifts is bounded by the basis size times the modulus ratio. -/
theorem radix_split_lift_error_prob_le (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : DigitSampleSpace → modularBasisCoordinates D N} {R₁ : DigitSampleSpace → modularBasisCoordinates D (N₁ / s)}
    (hL : IsLocallyUniform L) (hR : IsLocallyUniform R₁) (hOriginalAndRadixNoiseIndep : Indep L R₁) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (L ω) ≠ liftModularBasisVector b (randomizedRadixResidue s (L ω) (R₁ ω)) + (s : O) * liftModularBasisVector b (randomizedRadixQuotient s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  rw [mul_div_assoc]
  refine event_prob_le_sum_bound (A := fun j ω ↦ (L ω j).val < N₁) ?_ ?_
  · intro ω h
    contrapose! h
    rw [← nsmul_eq_mul]
    apply b.repr.injective
    ext j
    simp only [map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, basis_repr_lift_modular_vector]
    have hr := (R₁ ω j).val_lt.le.trans (Nat.div_le_div_right (h j))
    rw [nsmul_eq_mul, radix_residue_val_eq hs₁, randomizedRadixQuotient, ← Nat.cast_sub hr,
      ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (digit_val_div_lt (Nat.mul_div_cancel' hs).symm _))]
    have he := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div (L ω j).val s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr] at he ⊢
    linear_combination -he
  · exact fun j ↦ ScalarCarryProb.prob_val_lt_le_div ((locally_uniform_pi_iff.mp hL).1 j) N₁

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

private theorem cast_sample_apply {A B : Type} (h : A = B) (f : DigitSampleSpace → A) (o : DigitSampleSpace) :
    cast (congrArg (fun L ↦ DigitSampleSpace → L) h) f o = cast h (f o) := by
  subst B
  rfl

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

theorem lift_updated_sample_at_index {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α))
    (α₀ : κ) {M : ℕ} (X : DigitSampleSpace → modularBasisCoordinates D M) :
    (fun o ↦ liftModularBasisVector b (updateModularSample fixedEntryIndex α₀ X α₀ o)) = fun o ↦ liftModularBasisVector b (X o) := by
  funext o
  have h {n : ℕ} (hn : M = n) :
      liftModularBasisVector b ((cast (congrArg (fun m ↦ DigitSampleSpace → modularBasisCoordinates D m) hn) X) o) =
        liftModularBasisVector b (X o) := by
    subst n
    rfl
  simpa [updateModularSample] using h (Function.update_self α₀ M N).symm

theorem uniform_coordinate_partition {N : κ → ℕ} [∀ α, NeZero (N α)] {fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)} (α₀ : κ)
    (h : IsLocallyUniform fun o α ↦ fixedEntryIndex α o) : IsLocallyUniform (commonRefinement (fixedEntryIndex α₀) (externalCoordinates fixedEntryIndex α₀)) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt α₀ fun α ↦ modularBasisCoordinates D (N α))

theorem uniform_update_and_aux_of_external {N : κ → ℕ} [∀ α, NeZero (N α)] (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : DigitSampleSpace → modularBasisCoordinates D M} {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement (commonRefinement X Z) (externalCoordinates fixedEntryIndex α₀))) :
    haveI := updated_modulus_ne_zero N α₀ M
    IsLocallyUniform fun o ↦ ((fun α ↦ updateModularSample fixedEntryIndex α₀ X α o), Z o) := by
  haveI := updated_modulus_ne_zero N α₀ M
  have hO : ∀ α : {α // α ≠ α₀}, modularBasisCoordinates D (N α) = modularBasisCoordinates D (Function.update N α₀ M α) := by simp_all
  convert DigitProbabilityLemmas.locally_uniform_comp_equiv h
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast (by simp)) (Equiv.piCongrRight fun α ↦ Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α ↦ modularBasisCoordinates D (Function.update N α₀ M α)).symm) (Equiv.refl _))))) using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  by_cases hα : α = α₀
  · subst α
    simp [Equiv.piSplitAt, updateModularSample, ModularCoordinateCasts.cast_sample_apply]
  · simp [Equiv.piSplitAt, updateModularSample, externalCoordinates, hα, ModularCoordinateCasts.cast_sample_apply]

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

theorem modular_repr_eq_iff_sub_eq_mul (b : Module.Basis D ℤ O) q t t' :
    reduceBasisCoords b q t = reduceBasisCoords b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  change (reduceBasisCoordsHom b q) t = (reduceBasisCoordsHom b q) t' ↔ _
  rw [← sub_eq_zero, ← map_sub]
  exact (reduce_basis_coords_eq_zero_iff b q _).trans Ideal.mem_span_singleton

open ZMod in
theorem reduce_lift_translate_repr_of_dvd (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : modularBasisCoordinates D q) t :
    reduceBasisCoords b s (liftModularBasisVector b (translateModularCoords b x t)) = reduceBasisCoords b s (liftModularBasisVector b x + t) := by
  funext j
  simp only [reduceBasisCoords, basis_repr_lift_modular_vector, Pi.add_apply, Finsupp.add_apply,
    Int.cast_add, Int.cast_natCast, ← cast_eq_val (R := ZMod s), ← castHom_apply (h := h),
    translateModularCoords, map_add, map_intCast]

theorem modular_repr_mul_congr (b : Module.Basis D ℤ O) {q : ℕ} π {t t'}
    (h : reduceBasisCoords b q t = reduceBasisCoords b q t') : reduceBasisCoords b q (π * t) = reduceBasisCoords b q (π * t') := by
  rw [modular_repr_eq_iff_sub_eq_mul] at h ⊢
  obtain ⟨e, he⟩ := h
  exact ⟨π * e, by grind⟩

open Classical Finset in
/-- The fibers of multiplication by a kernel generator in modular coordinates have the zero-fiber size on the reduction kernel and are empty elsewhere. -/
theorem card_modular_mul_fiber_eq_of_kernel {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hRefinementBound : s ∣ ρ) w :
    (univ.filter fun r : modularBasisCoordinates D ρ ↦ reduceBasisCoords b s (π * liftModularBasisVector b r) = reduceBasisCoords b s w).card =
      if ι w = 0 then (univ.filter fun r : modularBasisCoordinates D ρ ↦ reduceBasisCoords b s (π * liftModularBasisVector b r) = 0).card
      else 0 := by
  split_ifs with hw
  · obtain ⟨a, e, rfl⟩ := Ideal.mem_span_pair.1 (hπ.symm ▸ RingHom.mem_ker.mpr hw)
    have he : reduceBasisCoordsHom b s (e * (s : O)) = 0 :=
      (reduce_basis_coords_eq_zero_iff b s _).2 (Ideal.mem_span_singleton'.2 ⟨e, rfl⟩)
    refine card_equiv (Equiv.addRight (reduceBasisCoords b ρ (-a))) fun r ↦ ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
    change _ ↔ reduceBasisCoords b s (π * liftModularBasisVector b (translateModularCoords b r (-a))) = _
    
    rw [modular_repr_mul_congr b π (reduce_lift_translate_repr_of_dvd b hRefinementBound r (-a))]
    simp [mul_comm a π, ← sub_eq_add_neg, mul_sub, ← reduce_basis_coords_hom_apply, he, sub_eq_zero]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro r _ hr
    obtain ⟨f, hf⟩ := (modular_repr_eq_iff_sub_eq_mul b s _ _).1 hr.symm
    exact hw (RingHom.mem_ker.mp (hπ ▸
      Ideal.mem_span_pair.2 ⟨liftModularBasisVector b r, f, by linear_combination -hf⟩))

end ModularCoordinateCongruences

open ModularCoordinateCongruences

open Classical Finset in
private theorem card_modular_coset_lifts_eq_indicator (b : Module.Basis D ℤ O) {s N M : ℕ}
  [NeZero N] [NeZero M] (hNM : N = s * M) (u : O) (c : modularBasisCoordinates D N) :
    (univ.filter fun z : modularBasisCoordinates D M ↦
      reduceBasisCoords b N (u + (s : O) * liftModularBasisVector b z) = c).card =
    if reduceBasisCoords b s u = reduceBasisCoords b s (liftModularBasisVector b c) then 1 else 0 := by
  subst N
  have hs : (s : ℤ) ≠ 0 := by aesop
  have key (a a' : O) : reduceBasisCoords b (s * M) ((s : O) * a) = reduceBasisCoords b (s * M) ((s : O) * a') ↔
      reduceBasisCoords b M a = reduceBasisCoords b M a' := by
    simp only [funext_iff, reduceBasisCoords]
    simp_rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul,
      ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub, Nat.cast_mul, mul_dvd_mul_iff_left hs]
  split_ifs with hc
  · obtain ⟨a, ha⟩ := (modular_repr_eq_iff_sub_eq_mul b s _ _).1 hc.symm
    have he : u + (s : O) * a = liftModularBasisVector b c := by linear_combination -ha
    refine card_eq_one.2 ⟨reduceBasisCoords b M a, ?_⟩
    ext z
    rw [← reduce_basis_coords_lift b c, ← he]
    simp only [mem_filter, mem_univ, true_and, mem_singleton, reduce_basis_coords_add, add_right_inj,
      key, reduce_basis_coords_lift]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro z _ hz
    obtain ⟨a, ha⟩ := (modular_repr_eq_iff_sub_eq_mul b (s * M) _ _).1 (hz.trans (reduce_basis_coords_lift b c).symm)
    apply hc
    refine (modular_repr_eq_iff_sub_eq_mul b s _ _).2 ⟨(M : O) * a - liftModularBasisVector b z, ?_⟩
    push_cast at ha
    linear_combination ha

namespace ScaledLiftCoordinates

open Finset in
private theorem scaled_sum_lt {s M N₁ a z : ℕ} (hs : 0 < s) (hd : s ∣ N₁) (ha : a < N₁)
    (hz : z + N₁ / s < M) : a + s * z < s * M := by
  have h := Nat.mul_lt_mul_of_pos_left hz hs
  rw [Nat.mul_add, Nat.mul_div_cancel' hd] at h
  omega

end ScaledLiftCoordinates

open ScaledLiftCoordinates ModularTranslation in
/-- An independent uniform high-digit shift produces a wrap with probability at most the basis size times the intermediate-to-final modulus ratio. -/
theorem scaled_lift_wrap_prob_le (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {X₁ : DigitSampleSpace → modularBasisCoordinates D N₁} {T : DigitSampleSpace → O} {Z' : DigitSampleSpace → modularBasisCoordinates D M}
    (integerNodeProjectiveConv : IsLocallyUniform Z') (hi : Indep Z' fun ω ↦ (X₁ ω, T ω)) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω))) ≠
      liftModularBasisVector b (translateModularCoords b (X₁ ω) (T ω)) + (s : O) * liftModularBasisVector b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs := Nat.pos_of_dvd_of_pos hRadixDvdIntermediateModulus (Nat.pos_of_neZero _)
  rw [mul_div_assoc]
  refine event_prob_le_sum_bound (A := fun j ω ↦ M ≤ (Z' ω j).val + N₁ / s) ?_ ?_
  · intro ω hω
    by_contra! h
    apply hω
    apply b.repr.injective
    ext j
    simp only [basis_repr_lift_modular_vector, reduceBasisCoords, map_add, Finsupp.add_apply]
    simp_rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul,
      basis_repr_lift_modular_vector, ZMod.val_intCast]
    apply Int.emod_eq_of_lt (by positivity)
    exact_mod_cast hNM.symm ▸ scaled_sum_lt hs hRadixDvdIntermediateModulus
      (translateModularCoords b (X₁ ω) (T ω) j).val_lt (h j)
  · intro j
    refine (ScalarCarryProb.prob_upper_wrap_le_div
      (uniform_of_distinct_digit_coordinates integerNodeProjectiveConv j) (N₁ / s)).trans_eq ?_
    rw [Nat.cast_div hRadixDvdIntermediateModulus (by positivity), hNM, Nat.cast_mul]
    field_simp

end ShuktaAnalysis.Field.ModularKernelLifts
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations
open Shukta.DigitFiltrations.DigitProbability Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem map_eq_of_modular_repr_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t'} (h : reduceBasisCoords b q t = reduceBasisCoords b q t') : ι t = ι t' := by
  obtain ⟨a, ha⟩ := (ModularKernelLifts.ModularCoordinateCongruences.modular_repr_eq_iff_sub_eq_mul b _ _ _).1 h
  simpa [map_sub, map_mul, RingHom.mem_ker.mp hq, sub_eq_zero] using congrArg ι ha

open RingHom in
private theorem kernel_generators_mem_of_span_eq {K : Type} [CommRing K] {ι : O →+* K} {π} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = ker ι) : π ∈ ker ι ∧ ((s : ℕ) : O) ∈ ker ι := by
  rw [← hπ]
  bound

/-- Adds the two kernel shifts to the input modular vector and returns the coordinates modulo the final modulus. -/
def randomizedKernelLift (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M} (x : modularBasisCoordinates D N₁) (r : modularBasisCoordinates D ρ)
    (z : modularBasisCoordinates D M) :=
  reduceBasisCoords b N (liftModularBasisVector b (translateModularCoords b x (π * liftModularBasisVector b r)) + (s : O) * liftModularBasisVector b z)

open RingHom in
/-- When the low coordinates agree, the randomized kernel lift has the residue of the specified comparison vector. -/
theorem kernel_lift_reduction_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = ker ι) (hNM : N = s * M) (hRadixDvdIntermediateModulus : s ∣ N₁) {x : modularBasisCoordinates D N₁}
    {l : modularBasisCoordinates D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : modularBasisCoordinates D ρ)
    (z : modularBasisCoordinates D M) : ι (liftModularBasisVector b (randomizedKernelLift b π s N x r z)) = ι (liftModularBasisVector b l) := by
  obtain ⟨hKernelGeneratorCondition, hsk⟩ := kernel_generators_mem_of_span_eq hπ
  unfold randomizedKernelLift
  rw [map_eq_of_modular_repr_eq ι b ((ker ι).mem_of_dvd (map_dvd (Nat.castRingHom O) ⟨M, hNM⟩) hsk) (reduce_basis_coords_lift b _), map_add,
    map_eq_of_modular_repr_eq ι b ((ker ι).mem_of_dvd (map_dvd (Nat.castRingHom O) hRadixDvdIntermediateModulus) hsk)
      (ModularKernelLifts.ModularCoordinateCongruences.reduce_lift_translate_repr_of_dvd b dvd_rfl x _)]
  simpa [mem_ker.mp hsk, mem_ker.mp hKernelGeneratorCondition] using
    map_eq_of_modular_repr_eq ι b hsk (funext fun j ↦ by simpa [reduceBasisCoords, basis_repr_lift_modular_vector] using hx j)

open Classical Finset in
private theorem event_prob_of_constant_fiber {Γ Δ : Type} [Fintype Γ]
    {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (hi : Indep E Z)
    (P : Δ → Γ → Prop) (Q : Δ → Prop) (k : ℕ)
    (hf : ∀ z, (univ.filter (P z)).card = if Q z then k else 0) :
    uniformEventProb (fun ω ↦ P (Z ω) (E ω)) =
      (k : ℝ) / Fintype.card Γ * uniformEventProb (fun ω ↦ Q (Z ω)) := by
  obtain ⟨s, hs⟩ := exists_finset_cover_of_local hi.2.1
  rw [eventProb_eq_uniform_slice_average hE hi P, Fintype.expect_eq_sum_div_card,
    sum_congr rfl (fun c _ ↦ (uniform_event_prob_comp_equiv hi.2.1 (fun z ↦ P z c) hs).trans
      (sum_filter _ _)), sum_comm, uniform_event_prob_comp_equiv hi.2.1 Q hs,
    div_mul_eq_mul_div, mul_sum, sum_filter]
  congr 1
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, hf]
  split_ifs <;> simp

open Finset in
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
  have hs := (kernel_generators_mem_of_span_eq hπ).2
  have hN := (RingHom.ker ι).mem_of_dvd (map_dvd (Nat.castRingHom O) ⟨M, hNM⟩) hs
  let Y ω := randomizedKernelLift b π s N (X₁ ω) (R ω) (Z' ω)
  let f := (reduceBasisCoordsHom b N).liftOfRightInverseAux (liftModularBasisVector b)
    (reduce_basis_coords_lift b) ι.toAddMonoidHom (fun t ht ↦
      ((Ideal.span_singleton_le_iff_mem (RingHom.ker ι)).2 hN) ((reduce_basis_coords_eq_zero_iff b N t).1 ht))
  change Indep (fun ω ↦ f (L ω)) W at hResidueIndepExternal
  have hf ω : ι (liftModularBasisVector b (X₁ ω)) = f (L ω) :=
    map_eq_of_modular_repr_eq ι b hs (funext fun j ↦
      by simpa [reduceBasisCoords, basis_repr_lift_modular_vector] using hX ω j)
  have hY : Loc Y := loc_map_pair hi.2.1 hi.1 fun p e ↦ randomizedKernelLift b π s N p.2.2 e.1 e.2
  let C := modularBasisCoordinates D N
  let E := modularBasisCoordinates D ρ × modularBasisCoordinates D M
  let k := (univ.filter fun r : modularBasisCoordinates D ρ ↦
    reduceBasisCoords b s (π * liftModularBasisVector b r) = 0).card
  have hk (x : modularBasisCoordinates D N₁) (c : C) :
      (univ.filter fun e : E ↦
        randomizedKernelLift b π s N x e.1 e.2 = c).card =
      if ι (liftModularBasisVector b x) = f c then k else 0 := by
    unfold randomizedKernelLift
    rw [card_filter, Fintype.sum_prod_type]
    simp_rw [← card_filter, ModularKernelLifts.card_modular_coset_lifts_eq_indicator b hNM,
      ModularKernelLifts.ModularCoordinateCongruences.reduce_lift_translate_repr_of_dvd b hRadixDvdIntermediateModulus,
      reduce_basis_coords_add, add_comm (reduceBasisCoords b s (liftModularBasisVector b x)),
      ← eq_sub_iff_add_eq]
    rw [← card_filter]
    simp_rw [← reduce_basis_coords_hom_apply, ← map_sub, reduce_basis_coords_hom_apply]
    erw [ModularKernelLifts.ModularCoordinateCongruences.card_modular_mul_fiber_eq_of_kernel b ι hπ hRefinementBound,
      map_sub, sub_eq_zero]
    exact if_congr eq_comm rfl rfl
  let a := (k : ℝ) / Fintype.card E
  have hp (c : C) (Q : Δ → Prop) :=
    event_prob_of_constant_fiber hKernelNoisePairUniform hi
      (fun y e ↦ randomizedKernelLift b π s N y.2.2 e.1 e.2 = c ∧ Q y.1)
      (fun y ↦ ι (liftModularBasisVector b y.2.2) = f c ∧ Q y.1) k (fun y ↦ by
        by_cases h : Q y.1
        · simpa only [h, and_true] using hk y.2.2 c
        · simp [h])
  simp only [hf] at hp
  have hm c : uniformEventProb (fun ω ↦ Y ω = c) =
      a * uniformEventProb (fun ω ↦ f (L ω) = f c) := by simpa only [and_true] using hp c (fun _ ↦ True)
  refine ⟨⟨hY, fun c ↦ ?_⟩, hY, hW, fun c w ↦ ?_⟩
  · have he (d : C) :
        uniformEventProb (fun ω ↦ Y ω = d) = uniformEventProb (fun ω ↦ Y ω = c) := by
      simp only [hm]
      rw [event_prob_of_locally_uniform hL (fun x ↦ f x = f d),
        event_prob_of_locally_uniform hL (fun x ↦ f x = f c)]
      simp only [SharedLabelAssignment.uniformEventProb]
      rw [AddMonoidHom.card_fiber_eq_of_mem_range f ⟨d, rfl⟩ ⟨c, rfl⟩]
    apply (eq_div_iff (by positivity)).2
    simpa only [he, sum_const, card_univ, nsmul_eq_mul, mul_comm] using
      sum_fiber_dens_eq_one hY (s := univ) (fun _ ↦ mem_univ _)
  · rw [hp c (· = w), eventProb_indep_and_value_eq_mul hResidueIndepExternal ((· = f c)),
      ← mul_assoc, ← hm]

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

private theorem scaled_product_bound {B x y a b : ℝ} {m n : ℤ} (hB : 1 ≤ B) (k : ℤ)
    (hx : x ≤ a * B ^ m) (hy : y ≤ b * B ^ n) (h : m + n ≤ k := by decide)
    (hy₀ : 0 ≤ y := by positivity) (ha : 0 ≤ a := by positivity) : x * y ≤ a * b * B ^ k := by
  have hB₀ : 0 < B := by linarith
  have hb := nonneg_of_mul_nonneg_left (hy₀.trans hy) (zpow_pos hB₀ n)
  refine (mul_le_mul hx hy hy₀ (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← zpow_add₀ hB₀.ne']
  gcongr

private theorem scaled_power_bound {B x a : ℝ} {m n k : ℤ} (hB : 1 ≤ B)
    (hx : x ≤ a * B ^ m) (h : m + n ≤ k := by decide) (ha : 0 ≤ a := by positivity) :
    x * B ^ n ≤ a * B ^ k := by
  simpa only [one_mul, mul_one] using scaled_product_bound hB k hx
    (show B ^ n ≤ 1 * B ^ n by simp) h (ha := ha)

private theorem scaled_drop {B a : ℝ} (hB : 1 ≤ B) (m n : ℤ)
    (h : m ≤ n := by decide) (ha : 0 ≤ a := by positivity) : a * B ^ m ≤ a * B ^ n :=
  mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hB h) ha

private theorem zpow_gap {B : ℝ} (hB : 100 ≤ B) (m k : ℤ) (h : m + 1 ≤ k := by decide) :
    B ^ m ≤ B ^ k / 100 := by
  rw [le_div_iff₀ (by norm_num), mul_comm]
  simpa using scaled_power_bound (by linarith) (n := m) (k := k)
    (show (100 : ℝ) ≤ 1 * B ^ (1 : ℤ) by simpa) (by omega)

private theorem norm_add_one_bound {B x : ℝ} (hB : 2 ≤ B) (hx : x ≤ B ^ (3 : ℤ)) :
    x + 1 ≤ 1 * B ^ (4 : ℤ) := by
  norm_num only [zpow_ofNat, one_mul] at hx ⊢
  rw [pow_succ]
  nlinarith [one_le_pow₀ (by linarith : 1 ≤ B) (n := 3)]

/-- Bounds the combined norm and approximation terms in the shift estimate by the comparison base to power negative thirty-one. -/
theorem shift_error_terms_le_base_neg_pow {comparisonBase β tripleWindowVariable nN placedSectionNormSq : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 1 ≤ β) (hLocalRealizationWitness : β ≤ tripleWindowVariable) (hScalarNeZero : 0 ≤ nN)
    (hN : nN ≤ comparisonBase ^ 6) (hDistinguishedDigitCondition : 0 ≤ placedSectionNormSq) (hU : placedSectionNormSq ≤ comparisonBase ^ 6) :
    comparisonBase ^ (-40 : ℤ) * (nN + placedSectionNormSq) / 2 + 12 * (β * comparisonBase ^ (-140 : ℤ)) / ((comparisonBase ^ (-40 : ℤ)) ^ 2 * tripleWindowVariable) +
      2 * comparisonBase ^ (-200 : ℤ) / comparisonBase ^ (-40 : ℤ) ≤ comparisonBase ^ (-31 : ℤ) := by
  rename' comparisonBase => B, tripleWindowVariable => L, nN => N, placedSectionNormSq => U
  have hB : 1 ≤ B := by linarith
  have hL : 0 < L := by linarith
  have h₁ : B ^ (-40 : ℤ) * (N + U) / 2 ≤ B ^ (-34 : ℤ) := by
    have hNU : (N + U) / 2 ≤ 1 * B ^ (6 : ℤ) := by simp; linarith
    linarith only [scaled_power_bound hB (n := -40) (k := -34) hNU]
  have h₂ : 12 * (β * B ^ (-140 : ℤ)) / ((B ^ (-40 : ℤ)) ^ 2 * L) ≤ 12 * B ^ (-60 : ℤ) := by
    rw [div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hLocalRealizationWitness
      (show 0 ≤ 12 * (B ^ (-40 : ℤ)) ^ 2 * B ^ (-60 : ℤ) by positivity) using 1 <;> field_simp
  have h₃ : 2 * B ^ (-200 : ℤ) / B ^ (-40 : ℤ) = 2 * B ^ (-160 : ℤ) := by field_simp
  linarith only [h₁, h₂, h₃, zpow_gap hT (-34) (-31), scaled_drop (a := 12) hB (-60) (-34),
    scaled_drop (a := 2) hB (-160) (-34), show 0 ≤ B ^ (-31 : ℤ) by positivity]

open Real in
/-- A lower bound on the mesh size gives a lower bound on beta times one minus the exponential of the negative mesh. -/
theorem beta_div_twice_base_le_exp_gap {comparisonBase η β} (hT : 0 < comparisonBase) (hη : comparisonBase⁻¹ ≤ η) (hLogarithmicWidthBound : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * comparisonBase) ≤ (1 - exp (-η)) * β := by
  have hη0 := (inv_pos.mpr hT).trans_le hη
  rw [div_eq_inv_mul, mul_inv, exp_neg]
  refine mul_le_mul_of_nonneg_right ?_ hβ
  have he := inv_anti₀ (by linarith : 0 < η + 1) (add_one_le_exp η)
  have hk : (η + 1)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  norm_num
  linarith

theorem twice_base_neg_pow_le_succ_zpow {comparisonBase : ℝ} (hT : 2 ≤ comparisonBase) : 2 * comparisonBase ^ (-31 : ℤ) ≤ comparisonBase ^ (-30 : ℤ) := by
  rw [show (-30 : ℤ) = 1 + -31 by decide, zpow_add₀ (by linarith), zpow_one]
  gcongr

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open scoped NNReal
namespace ShuktaAnalysis.Field.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open CompletedFamilyFiltration in
/-- Bounds the scalar gap by ten times the error using the finite cardinality lower bound and the infinity scale restriction. -/
theorem scalar_probe_gap_le_ten_error {L H q δ o G c : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hH : H ≤ q * L / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ho : 0 ≤ o) (hqc : q * c ≤ G) (hG : L * G ≤ 2 * (1 + δ) * o * L + H * ((1 + δ) * o + c)) : c ≤ 10 * o := by
  by_contra! hc
  have h1 := mul_lt_mul_of_pos_left hc (show 0 < q by linarith)
  have h2 : 0 ≤ (q - 1) * o := by positivity
  have hX : 0 < q * c / 2 - 2 * (1 + δ) * o - q * (1 + δ) * o / 2 := by nlinarith
  nlinarith [show H * ((1 + δ) * o + c) ≤ q * L / 2 * ((1 + δ) * o + c) by bound]

open CompletedFamilyFiltration in
set_option maxHeartbeats 800000 in
/-- Finite residue and infinity slope bounds control the common fiber pairing in terms of the witness pairing and explicit errors. -/
theorem pairing_le_of_finite_slope_probes (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (tripleWindowVariable HI δ : ℝ≥0) (hLocalRealizationWitness : 0 < tripleWindowVariable) (hFirstDigitEntropy : 0 < HI) (hInfinityScaleLeHalfFiniteTotal : (HI : ℝ) ≤ V.card * tripleWindowVariable / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' infinityProbeFiltration : M.F} (hT : ValuedFiltration.IsOppositeFiltration T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, infinityProbeFiltration ⊞₂ Fs v = T) (baseAndLeftProfileMass distinguishedProfileMass N U e : ℝ)
    (hΦ : ∀ v ∈ V, radialNorm (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, radialNorm (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ conePairing (Φ v) (u v))
    {ξ η : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) (hη : η.HasFiniteFiltrationDegree) (hSourceWitnessNormSqLe : radialNorm ξ ^ 2 ≤ N + o₁) (hRateMulNNonneg : radialNorm η ^ 2 ≤ U + o₁)
    (hSourceInfinitySlopeLower : HI * distinguishedProfileMass - o ≤ asymptoticJetPairing OnePoint.infty (HI • infinityProbeFiltration) ξ - ξ.degreeDefect)
    (hTargetInfinitySlopeLower : -o ≤ asymptoticJetPairing OnePoint.infty (HI • infinityProbeFiltration) η - η.degreeDefect)
    (hSourceFiniteSlopeLower : ∀ v ∈ V, tripleWindowVariable * baseAndLeftProfileMass - o ≤ asymptoticJetPairing v (tripleWindowVariable • Fs v) ξ)
    (hTargetFiniteSlopeLower : ∀ v ∈ V, tripleWindowVariable * U - o ≤ asymptoticJetPairing v (tripleWindowVariable • Fs v) η)
    (hSourceSectionSlopeLower : ∀ v ∈ V, (δ * tripleWindowVariable : ℝ≥0) * N - o ≤ asymptoticJetPairing v ((δ * tripleWindowVariable) • Φ v) ξ)
    (hPlacedSectionSlopeLower : ∀ v ∈ V, tripleWindowVariable * U - o ≤ asymptoticJetPairing v (tripleWindowVariable • u v) η)
    (hSourceDualPairingLower : -HI * (baseAndLeftProfileMass + distinguishedProfileMass) - o ≤ HI * conePairing ξ (constantLift _ T'))
    (hTargetDualPairingLower : -HI * U - o ≤ HI * conePairing η (constantLift _ T')) :
    e ≤ conePairing ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * tripleWindowVariable) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < tripleWindowVariable := hLocalRealizationWitness
  have hd : (0 : ℝ) < δ := hδ
  have ht : (δ : ℝ) ≤ 1 := hδ1
  set χ := ξ ⊞₂ δ • η with hChosenProfileEq
  have hχ := hChosenProfileEq ▸ hξ.box (hη.smul δ)
  let g v z := asymptoticJetPairing v z ξ +
    δ * asymptoticJetPairing v z η - asymptoticJetPairing v z χ
  let a v := tripleWindowVariable • Fs v
  let b v := (δ * tripleWindowVariable) • Φ v
  let probe v := if g v (a v) ≤ g v (b v) then b v else a v
  have hprobe v : g v (a v) ≤ g v (probe v) ∧ g v (b v) ≤ g v (probe v) := by
    dsimp only [probe]
    split <;> grind
  obtain ⟨w, hw, hwmin⟩ := V.exists_min_image (fun v ↦ g v (probe v)) (Finset.card_pos.mp hq)
  have hqc : (V.card : ℝ) * g w (probe w) ≤ ∑ v ∈ V, g v (probe v) := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum V _ _ hwmin
  have hb := objective_add_le_box (insert OnePoint.infty V) (Function.update probe OnePoint.infty (HI • infinityProbeFiltration)) hξ (hη.smul δ)
  rw [← hChosenProfileEq, filtration_objective_smul] at hb
  have hinsert := ProjectiveSupportLimits.filtration_objective_insert (Λ := IsAdmissibleReindexing.frobeniusAction K p) (y := probe)
    (y' := Function.update probe OnePoint.infty (HI • infinityProbeFiltration)) hV
    (fun v hv ↦ Function.update_of_ne (ne_of_mem_of_not_mem hv hV) _ _)
  simp only [hinsert, Function.update_self] at hb
  unfold divisorDegree at hb
  have h1 := slope_sub_defect_le_fiber_pairing p OnePoint.infty w (HI • infinityProbeFiltration) hχ
  rw [cone_pairing_smul_right] at h1
  have hA := pairing_sum_le_pairing_box (χ.evaluationFiber w) infinityProbeFiltration (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.pairing_opposite_add_nonpos (χ.evaluationFiber w)
  have hD := inner_le_eval_inner χ (constantLift _ T') w
  rw [eval_const_filtration] at hD
  have hE := pairing_sum_le_pairing_box (constantLift _ T') ξ (δ • η)
  simp only [← hChosenProfileEq, cone_pairing_smul_left,
    cone_pairing_comm (constantLift _ T')] at hE
  have hB := slope_pairing_le_fiber_pairing χ w (tripleWindowVariable • Fs w)
  rw [cone_pairing_smul_left, cone_pairing_comm (Fs w)] at hB
  have hg := (hprobe w).1
  dsimp only [g, a] at hg
  have hg' := scalar_probe_gap_le_ten_error hL (by exact_mod_cast hq)
    hInfinityScaleLeHalfFiniteTotal hd.le ht ho hqc (by
      let L : ℝ := tripleWindowVariable
      simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination L * (hb + h1 + hSourceInfinitySlopeLower + hSourceDualPairingLower +
        (δ : ℝ) * (hTargetInfinitySlopeLower + hTargetDualPairingLower)) +
        L * (HI : ℝ) * (hA + hC + hD + hE) +
        (HI : ℝ) * (hSourceFiniteSlopeLower w hw + (δ : ℝ) * hTargetFiniteSlopeLower w hw + hg + hB))
  let L := tripleWindowVariable
  have ha := hSourceSectionSlopeLower w hw
  push_cast at ha
  let d := δ * L
  let z := d • Φ w
  let D := dist (L • u w) z
  have hdist : D ^ 2 ≤ (L : ℝ) ^ 2 * U + (d : ℝ) ^ 2 * N - 2 * (L * d * e) := by
    simp only [D, z, dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_smul,
      mul_pow, hu w hw, hΦ w hw, cone_pairing_comm (u w)]
    gcongr <;> exact he w hw
  have hp := slope_pairing_sub_le_dist_mul_norm η w (L • u w) z
  change _ ≤ D * radialNorm η at hp
  have hj := slope_pairing_sub_le_dist_mul_norm χ w z 0
  change _ - _ ≤ radialNorm (d • Φ w) * _ at hj
  rw [completed_filtration_pairing_zero, sub_zero, radial_norm_smul] at hj
  have hsq := two_mul_le_add_sq (radialNorm (Φ w)) (radialNorm χ)
  nth_rw 2 [hChosenProfileEq] at hsq
  rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, hΦ w hw] at hsq
  push_cast [d, L] at hdist hj
  have hgap := (hprobe w).2.trans hg'
  dsimp only [g, b] at hgap
  dsimp only [z, d, L] at hp hj
  let l : ℝ := tripleWindowVariable
  let t : ℝ := δ
  change e ≤ _ + t * (N + U) / 2 + 12 * o / (t ^ 2 * l) + 2 * o₁ / t
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ hd.le ht
  apply le_of_mul_le_mul_left (a := t ^ 2 * l ^ 2) _ (by positivity)
  calc
    _ ≤ t ^ 2 * l ^ 2 * (conePairing ξ η + t * (N + U) / 2) + 12 * o * l + 2 * t * l ^ 2 * o₁ := by
      have u : 0 ≤ (1 - t) * l * o := by positivity
      have v : 0 ≤ t * l ^ 2 * o₁ * (1 - t ^ 2 / 2) := by bound
      linear_combination l * (hgap + ha + hj) + (t * l ^ 2 / 2) * (hsq + hSourceWitnessNormSqLe) +
        t * l * (hPlacedSectionSlopeLower w hw + hp) +
        (t / 2) * (hdist + sq_nonneg (D - l * radialNorm η)) +
        ((t + t ^ 3) * l ^ 2 / 2) * hRateMulNNonneg + u + v
    _ = _ := by field_simp [show t ≠ 0 from hd.ne', show l ≠ 0 from hL.ne']

open CompletedFamilyFiltration in
theorem valuationFiltrationPairingSum (s : OnePoint K) (θ ε : ℝ≥0) (hParameterPositive : 0 < θ) (hParameterAtMostOne : θ < 1) (hε : 0 < ε) {m o localProfileTolerance}
    {z₀ y : M.F} {ζ : FrobeniusFamilyFiltration p M}
    (h1 : m / θ - o ≤ asymptoticJetPairing s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * radialNorm y ^ 2 - o ≤ asymptoticJetPairing s ((ε / (1 - θ)) • y) ζ)
    (h3 : conePairing z₀ y ≤ m) (h4 : dist (ζ.evaluationFiber s) y ≤ localProfileTolerance) :
    ε * radialNorm y ^ 2 - o - radialNorm z₀ * localProfileTolerance ≤ asymptoticJetPairing s (z₀ ⊞₂ ε • y) ζ - asymptoticJetPairing s z₀ ζ := by
  have hMixingParameterLtOne : (θ : ℝ) < 1 := hParameterAtMostOne
  have hMixingParameterPosReal : (0 : ℝ) < θ := hParameterPositive
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub hParameterAtMostOne.le
  have ht : (θ : ℝ) ∈ Set.Icc 0 1 := ⟨θ.2, hParameterAtMostOne.le⟩
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by rw [← hsub, Real.toNNReal_coe]
  have hcon := slope_pairing_has_pairing_properties (ξ := ζ) (s := s) ((ε / (1 - θ)) • y) (θ⁻¹ • z₀) θ ht
  rw [geodesic_interpolate_eq_box _ _ ht, Real.toNNReal_coe, hB, smul_smul, smul_smul,
    mul_div_cancel₀ _ (tsub_pos_of_lt hParameterAtMostOne).ne', mul_inv_cancel₀ hParameterPositive.ne',
    one_smul, cone_box_comm] at hcon
  have hFiberCardOrComparison := slope_pairing_le_fiber_pairing (ξ := ζ) (s := s) (z := z₀)
  have hlip := MetricCone.cone_pairing_sub_le_norm_mul_dist z₀ (ζ.evaluationFiber s) y
  rw [NNReal.coe_div, hsub] at h2
  have ha := mul_le_mul_of_nonneg_left h1 hMixingParameterPosReal.le
  have hb := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hMixingParameterLtOne.le)
  rw [mul_sub, mul_div_cancel₀ _ hMixingParameterPosReal.ne'] at ha
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 - (θ : ℝ) ≠ 0)] at hb
  linarith only [ha, hb, hcon, hFiberCardOrComparison, hlip, h3,
    mul_le_mul_of_nonneg_left h4 (radial_norm_nonneg z₀)]

open CompletedFamilyFiltration in
theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β'} {z₀ n' y y' : M.F} {ζ ω : FrobeniusFamilyFiltration p M}
    (hPreservedCondition : ValuedFiltration.IsOppositeFiltration z₀ n') (hk : ValuedFiltration.IsSplitAlongFiltration z₀ n' y)
    (hPairingComparison : ε * radialNorm y ^ 2 - g ≤ asymptoticJetPairing s (z₀ ⊞₂ ε • y) ζ - asymptoticJetPairing s z₀ ζ)
    (hζ : radialNorm ζ ^ 2 ≤ radialNorm y ^ 2 + o₁) (hω : ω.HasFiniteFiltrationDegree) (hβ : β ≤ asymptoticJetPairing s z₀ ω - ω.degreeDefect)
    (hFiberCardOrComparison : dist (ω.evaluationFiber w) y' ≤ o₂) (hβ' : -β' ≤ conePairing y' n') :
    ε * conePairing ζ ω ≤ ε * conePairing y' y + β' - β + o₂ * (radialNorm z₀ + ε * radialNorm y) +
      radialNorm ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  set z₁ := z₀ ⊞₂ ε • y with hz₁
  have hε := ε.2
  have hdist : dist z₀ z₁ = ε * radialNorm y := by rw [hz₁, dist_left_box_eq_radial_norm, radial_norm_smul]
  have hPairingEstimate := pairing_sub_ge_inner_sub_error (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [completed_filtration_pairing_smul, completed_filtration_pairing_smul, radial_norm_smul, cone_pairing_smul_left, hdist] at hPairingEstimate
  have hsq : (ε * radialNorm y) ^ 2 + (ε * radialNorm ζ) ^ 2 - 2 * (ε * asymptoticJetPairing s z₁ ζ - ε * asymptoticJetPairing s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    nlinarith
  have hScaleIdentity := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (radial_norm_nonneg ω)
  have transportSlotNode := slope_sub_defect_le_fiber_pairing p s w z₁ hω
  have ho₂ := dist_nonneg.trans hFiberCardOrComparison
  have hfy := MetricCone.cone_pairing_sub_le_norm_mul_dist z₁ (ω.evaluationFiber w) y'
  simp only [cone_pairing_comm z₁] at hfy
  have hnz : radialNorm z₁ ≤ radialNorm z₀ + ε * radialNorm y := by
    simpa [radialNorm, dist_comm z₁ z₀, hdist, add_comm] using dist_triangle z₁ z₀ (0 : M.F)
  have branchPlace : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, cone_box_comm z₀, ValuedFiltration.IsOppositeFiltration.box_box_opposite_cancel hPreservedCondition (ValuedFiltration.IsOppositeFiltration.is_split_along_smul hPreservedCondition hk ε)]
  have hConvolutionClosed := pairing_sum_le_pairing_box y' z₁ n'
  rw [branchPlace, cone_pairing_smul_right] at hConvolutionClosed
  linarith [hfy.trans (mul_le_mul_of_nonneg_left hFiberCardOrComparison (radial_norm_nonneg _)),
    mul_le_mul_of_nonneg_right hnz ho₂]

@[simp] theorem forward_point_twist_zero s : (IsAdmissibleReindexing.frobeniusAction K p).up 0 s = s := by
  simp [IsAdmissibleReindexing.up]

variable (j : ℕ)

end ShuktaAnalysis.Field.FrobeniusPairingEstimates

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IteratedFrobeniusPullback

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.FrobeniusPairingEstimates

variable {P : Nat.Primes} {M : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (j : ℕ)

open ENNReal in
theorem has_finite_degree {ξ} (hξ : ξ.HasFiniteFiltrationDegree) :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).HasFiniteFiltrationDegree := (ProjectiveSupportLimits.iterate_twist_filtration_invariants j ξ ξ).2.1.trans_ne (mul_ne_top coe_ne_top hξ)

theorem evaluationFiber ξ s :
    ((CompletedFamilyFiltration.frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ).evaluationFiber s = ξ.evaluationFiber ((primeClosureFrobeniusAction P).up j s) := ProjectiveSupportLimits.eval_iterate_forward_twist j ξ s

open CompletedFamilyFiltration in
theorem realization_norm_eq ξ : radialNorm ((frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) = radialNorm ξ := by
  rw [← norm_completed_filtration_eval _ OnePoint.infty, evaluationFiber,
    norm_completed_filtration_eval]

open CompletedFamilyFiltration in
/-- Relates the cone pairing after iterated Frobenius to the original realization pairing. -/
theorem cone_pairing_iterate_frobenius ξ (y : M.F) :
    conePairing ((frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) (constantLift (primeClosureFrobeniusAction P) y) = conePairing ξ (constantLift (primeClosureFrobeniusAction P) y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (forward_twist_filtration_invariants _ (constantLift
      (primeClosureFrobeniusAction P) y) OnePoint.infty 0).1.trans ih

open CompletedFamilyFiltration in
theorem level_pairing_eq_scaled_value ξ s (z : M.F) (r : ℝ≥0) :
    asymptoticJetPairing s (r • z) ((frobeniusAction (Λ := primeClosureFrobeniusAction P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * asymptoticJetPairing ((primeClosureFrobeniusAction P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  let Λ := primeClosureFrobeniusAction P
  have h := (ProjectiveSupportLimits.iterate_twist_filtration_invariants j ξ ξ).2.2 (Λ.up j s) ((r / Λ.Q j) • z)
  rw [Λ.inverse_iterate_apply_up, smul_smul, mul_div_cancel₀ _ (Λ.frobenius_Q_pos j).ne'] at h
  have hq : (primeClosureFrobeniusAction P).q = (P : ℕ) := rfl
  simpa [Λ, IsAdmissibleReindexing.Q, hq] using h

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
  have hq : (primeClosureFrobeniusAction P).q = (P : ℕ) := rfl
  simpa [CompletedFamilyFiltration.degreeDefect, IsAdmissibleReindexing.Q, hq] using
    congrArg ENNReal.toReal (ProjectiveSupportLimits.iterate_twist_filtration_invariants j ξ ξ).2.1

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IteratedFrobeniusPullback
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

namespace ThirtiethPowerBounds

theorem zpow_le_div_hundred_of_succ_le {comparisonBase : ℝ} (hT : 100 ≤ comparisonBase) {a b : ℤ} (hab : a + 1 ≤ b) : comparisonBase ^ a ≤ comparisonBase ^ b / 100 := zpow_gap hT a b hab

theorem zpow_thirtieth_power (comparisonBase : ℝ) (n : ℤ) : (comparisonBase ^ 30) ^ n = comparisonBase ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

/-- Bounds the rescaled norm error by the inverse 200th power of the original scale. -/
theorem add_one_mul_pow30_neg8_le_zpow_neg200 {comparisonBase x : ℝ} (hT : 100 ≤ comparisonBase) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ comparisonBase ^ 6) :
    (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) ≤ comparisonBase ^ (-200 : ℤ) := by
  rw [zpow_thirtieth_power]
  simpa only [one_mul, Int.reduceMul] using scaled_power_bound (by linarith : 1 ≤ comparisonBase) (n := -240) (k := -200)
    (norm_add_one_bound (by linarith) (by
      rw [zpow_ofNat]
      exact le_of_sq_le_sq (by simpa [← pow_mul] using hx) (by positivity)))

/-- The slope error at the thirtieth power scale satisfies the required inverse power estimate. -/
theorem slope_error_pow30_le_beta_zpow_neg140 {comparisonBase β : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 0 ≤ β) :
    20 * β * (comparisonBase ^ 30) ^ (-20 : ℤ) ≤ β * comparisonBase ^ (-140 : ℤ) := by
  rw [zpow_thirtieth_power]
  change 20 * β * comparisonBase ^ (-600 : ℤ) ≤ _
  have h := zpow_le_div_hundred_of_succ_le hT (a := -600) (b := -140) (by decide)
  have hp : 0 ≤ comparisonBase ^ (-140 : ℤ) := by positivity
  nlinarith

/-- Bounds the weighted norm error at the thirtieth power scale by beta times the inverse 140th power. -/
theorem mul_add_one_decay_le_beta_zpow_neg140 {comparisonBase β t x : ℝ} (hT : 100 ≤ comparisonBase) (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ comparisonBase ^ 6) : t * (x + 1) * (comparisonBase ^ 30) ^ (-8 : ℤ) ≤ β * comparisonBase ^ (-140 : ℤ) := by
  rw [mul_assoc]
  calc
    _ ≤ β * comparisonBase ^ (-200 : ℤ) := mul_le_mul ht (add_one_mul_pow30_neg8_le_zpow_neg200 hT hx0 hx) (by positivity) (hPositiveOrNonneg.trans ht)
    _ ≤ _ := by gcongr <;> first | linarith | decide

theorem zpow_neg40_mul_lo_le_beta {comparisonBase β tripleWindowVariable : ℝ} (hT : 100 ≤ comparisonBase) (hβ : 0 ≤ β) (hFiniteProbeScaleSign : 0 ≤ tripleWindowVariable)
    (hLocalRealizationWitness : tripleWindowVariable ≤ β * comparisonBase ^ 2) : comparisonBase ^ (-40 : ℤ) * tripleWindowVariable ≤ β := by
  rw [mul_comm]
  have h : tripleWindowVariable ≤ β * comparisonBase ^ (2 : ℤ) := by simpa using hLocalRealizationWitness
  simpa using scaled_power_bound (by linarith) (n := -40) (k := 0) h

open Real in
theorem log_one_add_le_sq_of_le_pow62 {T h} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : log (1 + h) ≤ T ^ 2 := by
  have hTargetNonzero : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ T) (n := 62)]
  have h2 := log_le_log (by linarith) h1
  rw [log_pow] at h2
  push_cast at h2
  nlinarith [log_le_sub_one_of_pos hTargetNonzero]

end ThirtiethPowerBounds
private theorem swap_error_from_bounds {B β ε a o g w : ℝ} (hB : 100 ≤ B) (hβ : 0 ≤ β)
    (hε : β / (2 * B) ≤ ε) (hw : w ≤ 2 * B ^ (3 : ℤ))
    (ha : a ≤ 30 * β * B ^ (-86 : ℤ) + 9 * ε * B ^ (-85 : ℤ))
    (ho : o ≤ B ^ (-85 : ℤ)) (hg : g ≤ 68 * β * B ^ (-86 : ℤ)) :
    a + w * √(ε ^ 2 * o + 2 * ε * g) ≤ ε * B ^ (-31 : ℤ) := by
  have h : 1 ≤ B := by linarith
  have hp : 0 < B := by positivity
  have he := (div_nonneg hβ (by positivity)).trans hε
  have hb : β ≤ 2 * ε * B ^ (1 : ℤ) := by
    rw [zpow_one]
    linarith only [(div_le_iff₀ (by positivity)).1 hε]
  have hβv : β * B ^ (-86 : ℤ) ≤ 2 * ε * B ^ (-85 : ℤ) :=
    scaled_power_bound h hb
  have hc : 273 * B ^ (-85 : ℤ) ≤ B ^ (-82 : ℤ) := by
    linarith only [zpow_gap hB (-85) (-84), zpow_gap hB (-84) (-82),
      show 0 ≤ B ^ (-82 : ℤ) by positivity]
  have hs : √(ε ^ 2 * o + 2 * ε * g) ≤ ε * B ^ (-41 : ℤ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, pow_two (B ^ (-41 : ℤ)), ← zpow_add₀ hp.ne']
    change _ ≤ ε ^ 2 * B ^ (-82 : ℤ)
    linear_combination ε ^ 2 * (ho + hc) + (2 * ε) * (hg + 68 * hβv)
  have hs' : w * √(ε ^ 2 * o + 2 * ε * g) ≤ 2 * ε * B ^ (-38 : ℤ) :=
    scaled_product_bound h (-38) hw hs
  have hm := scaled_drop (a := ε) h (-85) (-38)
  linarith only [ha, hβv, hs', hm, mul_le_mul_of_nonneg_left (zpow_gap hB (-38) (-31)) he, show 0 ≤ ε * B ^ (-31 : ℤ) by positivity]

namespace FrobeniusSwapErrors

open Real in
private theorem frobenius_residual_bounds {T β A k R : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β)
    (hβA : β ≤ A) (hA : 0 < A) (hk : 0 ≤ k)
    (hR : R = k * A * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) :
    R / (k * A) ≤ 4 * β * T ^ (-6 : ℤ) ∧ β * R / (k * A ^ 2) ≤ 4 * β * T ^ (-6 : ℤ) ∧
      4 * T ^ (-9 : ℤ) + √(2 * R / k) / A ≤ 7 * T ^ (-3 : ℤ) := by
  have h0 : 0 < T := by linarith
  have hr : √T / T ≤ 1 / 10 := by
    rw [div_le_iff₀ h0, sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hT)]
  have h : R ≤ 4 * β * T ^ (-6 : ℤ) * (k * A) := by
    rw [hR]
    have e : 24 * (√T / T) + 1 ≤ 4 := by linarith
    convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ k * A * β * T ^ (-6 : ℤ)) using 1 <;>
      field_simp <;> ring
  let d := T ^ (-3 : ℤ)
  have hd : d ^ 2 = T ^ (-6 : ℤ) := by dsimp [d]; field_simp
  rw [← hd] at h ⊢
  refine ⟨div_le_of_le_mul₀ (by positivity) (by positivity) h, ?_, ?_⟩
  · refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    nlinarith only [mul_le_mul_of_nonneg_left h hβ,
      mul_le_mul_of_nonneg_left hβA (by positivity : 0 ≤ 4 * β * d ^ 2 * k * A)]
  · have he : √(2 * R / k) / A ≤ 3 * d := by
      refine div_le_of_le_mul₀ hA.le (by positivity) ?_
      rw [sqrt_le_left (by positivity)]
      refine div_le_of_le_mul₀ hk (by positivity) ?_
      nlinarith only [h, mul_le_mul_of_nonneg_left hβA (by positivity : 0 ≤ 8 * k * A * d ^ 2),
        show 0 ≤ k * A ^ 2 * d ^ 2 by positivity]
    exact add_le_add (scaled_drop (a := 4) (by linarith : 1 ≤ T) (-9) (-3)) he |>.trans_eq (by ring)

/-- The Frobenius square root error is bounded by nine times the inverse cube of T. -/
theorem frobenius_sqrt_error_le_nine_zpow {T β MatchesOrbitActivity k} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hWitnessEstimate : β ≤ MatchesOrbitActivity) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * MatchesOrbitActivity * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / MatchesOrbitActivity ≤
      9 * T ^ (-3 : ℤ) := by
  exact (frobenius_residual_bounds hT (by linarith : 0 ≤ β) hWitnessEstimate
    (by linarith) hk.le rfl).2.2.trans (by gcongr <;> norm_num)

/-- The combined Frobenius swap errors are bounded by epsilon times the inverse thirty-first power of the base scale. -/
theorem frobenius_swap_error_le_eps_zpow {integerWindowGridPoint T β ε t nz baseSectionNormSq partnerNorm o₂ realizationError scaledLowerSlope Q slopeErrorTerm o₁ g : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * integerWindowGridPoint) ≤ ε) (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ β * integerWindowGridPoint ^ 3) (hNormNonneg : 0 ≤ nz) (hz : nz ≤ β * integerWindowGridPoint ^ 4)
    (hDerivedQuantityNonneg : 0 ≤ baseSectionNormSq) (hΦ : baseSectionNormSq ≤ integerWindowGridPoint ^ 3) (hPartnerWeightNonneg : 0 ≤ partnerNorm) (hω : partnerNorm ≤ 2 * integerWindowGridPoint ^ 3) (hSecondErrorNonneg : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (hApproxErrorNonneg : 0 ≤ realizationError) (hRealizationErrorLeInvPowFive : realizationError ≤ integerWindowGridPoint ^ (-145 : ℤ)) (hWeightNonnegative : 0 ≤ Q) (hQ : Q ≤ 3 * integerWindowGridPoint ^ 3)
    (hPositiveLimitOrScale : 0 ≤ scaledLowerSlope) (hl : scaledLowerSlope ≤ 3 * β * integerWindowGridPoint ^ 3) (hPairingErrorIdentity : slopeErrorTerm = 20 * β * T ^ (-20 : ℤ)) (hFirstErrorNonneg : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (baseSectionNormSq + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ scaledLowerSlope * realizationError + Q * (20 * β * T ^ (-20 : ℤ)) + β * (baseSectionNormSq + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * realizationError - -slopeErrorTerm + o₂ * (nz + ε * baseSectionNormSq) + partnerNorm * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * integerWindowGridPoint ^ (-31 : ℤ) := by
  subst T slopeErrorTerm
  rename' integerWindowGridPoint => B
  have hB : 1 ≤ B := by linarith
  have hb : 0 ≤ β := by linarith
  have he := (div_nonneg hb (by positivity)).trans hε
  simp only [ThirtiethPowerBounds.zpow_thirtieth_power, Int.reduceMul] at ho₂ ho₁ hg ⊢
  simp only [← zpow_ofNat B] at ht hz hΦ hω hQ hl
  have hR : realizationError ≤ 1 * B ^ (-145 : ℤ) := by simpa using hRealizationErrorLeInvPowFive
  have hn := norm_add_one_bound (by linarith) hΦ
  refine swap_error_from_bounds hT hb hε hω ?_ ?_ ?_
  · have a := scaled_product_bound hB (-86) ht hR
    have b := scaled_drop (a := 20 * β) hB (-600) (-86)
    have c := scaled_product_bound hB (-86) ho₂ hz
    have d := scaled_product_bound hB (-85) ho₂ (mul_le_mul_of_nonneg_left hΦ he)
    linarith only [a, b, c, d]
  · exact ho₁.trans (by simpa using scaled_power_bound hB (n := -240) (k := -85) hn)
  · have a := scaled_product_bound hB (-86) hl hR
    have b := scaled_product_bound hB (-86) hQ (le_refl (20 * β * B ^ (-600 : ℤ)))
    have hn' := mul_le_mul_of_nonneg_left hn hb
    rw [← mul_assoc, mul_one] at hn'
    have c := scaled_power_bound hB (n := -240) (k := -86) hn'
    have d := scaled_product_bound hB (-86) hz (le_refl (4 * B ^ (-270 : ℤ)))
    linarith only [hg, a, b, c, d]

end FrobeniusSwapErrors
namespace RescaledSlopeBounds


/-- Multiplying the slope error by a factor at most T preserves the required inverse power bound. -/
theorem mul_slope_error_le_beta_zpow_neg140 {integerWindowGridPoint T β Q : ℝ} (hT : 100 ≤ integerWindowGridPoint) (hCorrespondenceTransfer : T = integerWindowGridPoint ^ 30) (hβ : 0 < β) (hWeightNonnegative : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * integerWindowGridPoint ^ (-140 : ℤ) := by
  subst T
  rw [ThirtiethPowerBounds.zpow_thirtieth_power]
  rw [show (30 : ℤ) * -20 = -600 by decide]
  have hQ' : Q ≤ 1 * integerWindowGridPoint ^ (30 : ℤ) := by simpa using hQ
  have h := scaled_product_bound (by linarith) (-570) hQ'
    (le_refl (20 * β * integerWindowGridPoint ^ (-600 : ℤ)))
  nlinarith only [h, mul_le_mul_of_nonneg_left
    (ThirtiethPowerBounds.zpow_le_div_hundred_of_succ_le hT (a := -570) (b := -140) (by decide)) hβ.le,
    show 0 ≤ β * integerWindowGridPoint ^ (-140 : ℤ) by positivity]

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
  have hA := hβ.trans_le hWitnessEstimate
  have hT' : 100 ≤ T := hScaleErrorComparison ▸ hT.trans (le_self_pow₀ (by linarith) (by decide))
  obtain ⟨h₁, h₂, h₃⟩ := FrobeniusSwapErrors.frobenius_residual_bounds hT' hβ.le hWitnessEstimate hA hk hOr
  subst T
  rename' comparisonBase => B
  have hB : 1 ≤ B := by linarith
  have he := (div_nonneg hβ.le (by positivity)).trans hε
  have hN : ny ≤ B ^ 3 := le_of_sq_le_sq (by simpa [← pow_mul] using hy) (by positivity)
  have hw : partnerNorm ≤ 2 * B ^ 3 :=
    le_of_sq_le_sq (by nlinarith [one_le_pow₀ hB (n := 3)]) (by positivity)
  simp only [ThirtiethPowerBounds.zpow_thirtieth_power, Int.reduceMul] at h₁ h₂ h₃ ⊢
  simp only [← zpow_ofNat B] at ht hlo hN hw
  have hn := norm_add_one_bound (by linarith) hN
  have hR : realizationError ≤ 1 * B ^ (-145 : ℤ) := by simpa using hRealizationErrorLeInvPowFive
  have hF' : hPartitionComparison ≤ 1 * B ^ (1 : ℤ) := by simp; nlinarith
  have hf : t * hPartitionComparison ≤ β * B ^ (4 : ℤ) := by
    simpa only [mul_one] using scaled_product_bound hB 4 ht hF'
  have hlin := scaled_drop (a := 20 * β) hB (-600) (-86)
  refine swap_error_from_bounds hT hβ.le hε hw ?_ ?_ ?_
  · have a := scaled_product_bound hB (-86) ht hR
    have b := scaled_product_bound hB (-86) (le_refl (4 * B ^ (-270 : ℤ))) hf
    have c := scaled_product_bound hB (-85) (le_refl (4 * B ^ (-270 : ℤ))) (mul_le_mul_of_nonneg_left hN he)
    linarith only [a, b, c, hlin, show 0 ≤ β * B ^ (-86 : ℤ) by positivity,
      show 0 ≤ ε * B ^ (-85 : ℤ) by positivity]
  · simpa using scaled_power_bound hB (n := -240) (k := -85) hn
  · have a := scaled_product_bound hB (-86) hlo hR
    have hn' := mul_le_mul_of_nonneg_left hn hβ.le
    rw [← mul_assoc, mul_one] at hn'
    have b := scaled_power_bound hB (n := -240) (k := -86) hn'
    have c := scaled_product_bound hB (-86) hf h₃ (hy₀ := by positivity)
    have d := scaled_drop (a := 4 * β) hB (-180) (-86)
    linarith only [a, b, c, d, hlin, h₁, h₂, show 0 ≤ β * B ^ (-86 : ℤ) by positivity]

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

open Real in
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
  exp_width_le_prime_mul_gap : exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K
  profile_eq_one_on_tile : ∀ α i, iA α ≤ i → i < tileEnd α → (rankProfile α).rankProfile i = 1
  profile_eq_zero_above_tile : ∀ α i, tileEnd α ≤ i → (rankProfile α).rankProfile i = 0
  profile_depth_le_scale_depth : ∀ α, (rankProfile α).n ≤ sc.n
  Qs : Finset Nat.Primes
  aux_prime_conditions : ∀ Q ∈ Qs, IsDiscriminantCoprimePrime L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * exp (tileEnd α * g.η)) ≤ Q * (g.β * exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  component_modulus_factorization : ∀ α, componentModulus α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  full_modulus_eq_component_mul_tail : ∀ α, commonModulus = componentModulus α * v' α
  tower_factor_lower_bound : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((rankProfile α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  scale_pow_le_inner_factor : sc.T ^ c ≤ (v₁ : ℝ)
  aux_prime_product_lower_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  dim_mul_log_full_modulus_le_z : (Fintype.card w.D : ℝ) * log commonModulus ≤ z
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
    (∀ α, 16 * (g.β * exp (tileEnd α * g.η)) ≤ (p.1.P : ℕ) * (g.β * exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → LiftedFiltration L → ℝ
  primeWeightCap : LiftedFiltration L → ℝ
  weight_eq_zero_or_in_range : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  weight_le_prime_cap : ∀ α p, s α p ≤ primeWeightCap p
  prime_cap_nonneg : ∀ p, 0 ≤ primeWeightCap p
  a₂ : ℝ
  replicated_log_size_le : g.β / sc.T ≤ a₂
  replication_count_upper_bound : a₂ ≤ g.β * sc.T
  replication_size_lower_bound : ∀ α, g.β * exp (tileEnd α * g.η) ≤ a₂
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

private theorem truncated_outer_digits_eq {q m M v : ℕ} [NeZero (m * M * v)]
    (x : modularBasisCoordinates D q) :
    truncatedOuterDigits m M v (m * M * v) x = outerDigits m M v (lowerFrameTruncation (m * M * v) x) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  simp [truncatedOuterDigits, outerDigits, lowerFrameTruncation, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m M).mul_right v)]

open Nat in
open ZMod in
/-- Splitting coordinates into prefix and quotient digits gives a bijection for a factored modulus. -/
theorem bijective_prefix_tail_digits (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (componentModulus v' : ℕ) [NeZero q] [NeZero componentModulus] [NeZero v']
    (hq : q = componentModulus * v') : Function.Bijective (fun x : modularBasisCoordinates D q ↦ (lowerFrameTruncation componentModulus x, tailDigits componentModulus v' x)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦ ?_, by simp [hq, mul_pow]⟩
  funext j
  exact eq_of_radix_digits hq (nat_mod_eq_of_zmod_cast_eq (congrFun (congrArg Prod.fst h) j))
    (congrFun (congrArg Prod.snd h) j)

open Nat in
/-- The decomposition into middle and outer modular digit blocks is bijective. -/
theorem bijective_middle_outer_digits D [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : modularBasisCoordinates D q ↦ (middleDigits m0 M x, outerDigits m0 M v x)) := by
  subst q
  let e := (Equiv.prodCongr (Equiv.ofBijective _ (bijective_prefix_tail_digits D m0 M rfl)) (Equiv.refl (D → ZMod v)))
  have h := ((e.trans (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm |>.trans (Equiv.prodComm _ _)).bijective.comp
    (bijective_prefix_tail_digits D (m0 * M) v rfl)
  convert h using 1
  funext x
  refine Prod.ext (funext fun j ↦ ?_) (Prod.ext rfl (funext fun j ↦ ?_))
  · simp [e, middleDigits, tailDigits, lowerFrameTruncation, ZMod.val_natCast, -ZMod.natCast_val]
  · simp [e, outerDigits, lowerFrameTruncation, ZMod.val_natCast, -ZMod.natCast_val, ZMod.natCast_eq_natCast_iff',
      Nat.mod_mod_of_dvd _ (dvd_mul_right m0 M)]

end ModularSampleArithmetic

section Laws
open ModularSampleArithmetic

variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' componentModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero componentModulus] [NeZero q]

private def outerSplitEquiv :
    ((D → ZMod (v₁ * v')) × modularBasisCoordinates D m0) ≃
      ((D → ZMod v₁) × modularBasisCoordinates D m0) × (D → ZMod v') :=
  (Equiv.prodCongr (Equiv.ofBijective _ (bijective_prefix_tail_digits D v₁ v' rfl)) (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm))

open ZMod in
private theorem split_outer_digits (hq : q = m0 * M * v₁ * v') (x : modularBasisCoordinates D q) :
    outerSplitEquiv (outerDigits m0 M (v₁ * v') x) =
      (truncatedOuterDigits m0 M v₁ (m0 * M * v₁) x, tailDigits (m0 * M * v₁) v' x) := by
  have hv (j : D) : (x j).val / (m0 * M) < v₁ * v' :=
    digit_val_div_lt (by rw [hq, mul_assoc]) (x j)
  change ((lowerFrameTruncation v₁ (outerDigits m0 M (v₁ * v') x).1, _), _) = _
  refine Prod.ext (Prod.ext ?_ rfl) ?_ <;> funext j
  · simp only [lowerFrameTruncation, outerDigits, truncatedOuterDigits, val_natCast_of_lt (hv j),
      val_natCast, natCast_eq_natCast_iff', Nat.mod_mul_right_div_self, Nat.mod_mod]
  · simp [tailDigits, outerDigits, val_natCast_of_lt (hv j), Nat.div_div_eq_div_mul]

open Setoid in
/-- The full outer digits induce the same equivalence relation as the truncated outer digits together with the tail. -/
theorem ker_outer_digits_eq_ker_split_outer (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') :
    ker (outerDigits m0 M (v₁ * v') : modularBasisCoordinates D q → _) =
      ker (fun x ↦ (truncatedOuterDigits m0 M v₁ componentModulus x, tailDigits componentModulus v' x)) := by
  subst componentModulus
  refine ext fun x y ↦ ?_
  change _ = _ ↔ _ = _
  dsimp only
  rw [← split_outer_digits hq, ← split_outer_digits hq, (outerSplitEquiv (D := D)).injective.eq_iff]

/-- The prefix and tail digits of a uniform modular sample are jointly uniform. -/
theorem uniform_prefix_tail_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω ↦ lowerFrameTruncation componentModulus (X ω)) (fun ω ↦ tailDigits componentModulus v' (X ω))) := locally_uniform_comp_bijective hX (bijective_prefix_tail_digits D componentModulus v' hq)

/-- The middle digits, truncated outer digits and tail digits of a uniform sample are jointly uniform. -/
theorem uniform_middle_truncated_outer_tail (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (fun ω ↦ (middleDigits m0 M (X ω), truncatedOuterDigits m0 M v₁ componentModulus (X ω), tailDigits componentModulus v' (X ω))) := by
  subst componentModulus
  have h := locally_uniform_comp_bijective hX (bijective_middle_outer_digits D m0 M (v₁ * v') (by rw [hq, mul_assoc]))
  simpa only [Equiv.prodCongr_apply, Function.comp_apply, Prod.map, Equiv.refl_apply, split_outer_digits hq] using
    DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.prodCongr (Equiv.refl _) outerSplitEquiv)

/-- The middle and truncated outer digits of a uniform sample are jointly uniform. -/
theorem uniform_middle_truncated_outer_digits (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) :
    IsLocallyUniform (commonRefinement (fun ω ↦ middleDigits m0 M (X ω)) (fun ω ↦ truncatedOuterDigits m0 M v₁ componentModulus (X ω))) := DigitProbabilityLemmas.locally_uniform_fst_of_pair
  (DigitProbabilityLemmas.locally_uniform_comp_equiv
    (uniform_middle_truncated_outer_tail hA hq hX) (Equiv.prodAssoc _ _ _).symm)

variable {O : Type} [CommRing O]

open Nat in
private theorem lift_eq_middle_add_outer {v : ℕ} [NeZero v] (hq : q = m0 * M * v)
    (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) +
      outerDigitShift b m0 M (outerDigits m0 M v x) := by
  rw [liftModularBasisVector, liftModularBasisVector, outerDigitShift, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmid : (x j).val % (m0 * M) / m0 < M :=
    div_lt_of_lt_mul_right (pos_of_neZero m0) (mod_lt _ (mul_pos (pos_of_neZero m0) (pos_of_neZero M)))
  simp only [middleDigits, outerDigits, ZMod.val_natCast, mod_eq_of_lt hmid,
    mod_eq_of_lt (digit_val_div_lt hq (x j)), zsmul_eq_mul, Int.cast_natCast, cast_add, cast_mul]
  exact_mod_cast (congrArg (fun n : ℕ ↦ (n : O) * b j) (mixed_radix_nat_decomposition m0 M (x j).val)) |>.trans (by push_cast; ring)

/-- Decomposes the lifted vector into the scaled middle digits and the shift contributed by the outer digits. -/
theorem lift_eq_mul_middle_add_outer_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + outerDigitShift b m0 M (outerDigits m0 M (v₁ * v') x) := lift_eq_middle_add_outer (hq.trans (by rw [hA, mul_assoc])) b x

/-- Decomposes the lifted prefix into the scaled middle digits and the shift from its truncated outer digits. -/
theorem lift_prefix_eq_middle_add_outer_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b (lowerFrameTruncation componentModulus x) = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + outerDigitShift b m0 M (truncatedOuterDigits m0 M v₁ componentModulus x) := by
  subst componentModulus
  have h : middleDigits m0 M (lowerFrameTruncation (m0 * M * v₁) x) = middleDigits m0 M x := by
    funext j
    simp only [middleDigits, lowerFrameTruncation, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁)]
  simpa only [h, ← truncated_outer_digits_eq] using
    (lift_eq_middle_add_outer rfl b (lowerFrameTruncation (m0 * M * v₁) x))

/-- Expresses the lifted prefix using the middle digits and the truncated shift of the full outer digits. -/
theorem lift_prefix_eq_middle_add_cut_shift (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) :
    liftModularBasisVector b (lowerFrameTruncation componentModulus x) = (m0 : O) * liftModularBasisVector b (middleDigits m0 M x) + truncatedOuterShift b m0 M v₁ (outerDigits m0 M (v₁ * v') x) := by
  subst componentModulus
  have h := congrArg Prod.fst (split_outer_digits hq x)
  let r := outerDigits m0 M (v₁ * v') x
  change (lowerFrameTruncation v₁ r.1, r.2) = truncatedOuterDigits m0 M v₁ (m0 * M * v₁) x at h
  rw [lift_prefix_eq_middle_add_outer_shift rfl hq, ← h]
  simp only [r, outerDigitShift, truncatedOuterShift, lowerFrameTruncation, ZMod.val_natCast]

end Laws


end ShuktaAnalysis.Field
end
end
