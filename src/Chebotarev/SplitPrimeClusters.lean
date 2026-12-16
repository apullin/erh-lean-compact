module

public import Shukta.RationalExistence
public import NumberFieldTransfer.Scalars.IntegralCoordinates
import ShuktaDegree.Nodes.GridMidpointEstimates
public import PrimeEstimate.TiledWindowSums
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import NumberFieldTransfer.Nodes.LevelTransitions
public import PrimeEstimate.QuarticSmoothing
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole

/-! Constructs a Frobenius-invariant arithmetic Shukta and obtains short clusters of split primes with controlled generators and logarithmic mass. -/

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis
open Shukta

/-- There exists an arithmetic Shukta with exact localization of generating-step joins and Frobenius-invariant special-fiber ranks. -/
theorem exists_frobenius_invariant_shukta : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A ∧ Field.IsFrobeniusInvariant A := by
  obtain ⟨m⟩ := nonempty_filtered_construction_model
  obtain ⟨m'⟩ := m.toGaussianModel.nonempty_general_model_of_binary
  obtain ⟨P⟩ := m'.nonempty_lifted_shukta_model
  obtain ⟨Z⟩ := P.nonempty_shukta_construction_data
  obtain ⟨A, h1, h2⟩ := Z.exists_exact_frobenius_shukta
  exact ⟨A, h1, fun P _ _ _ _ t S ↦ h2 P t S⟩

end ShuktaAnalysis
end
namespace ShuktaAnalysis

open Real Filter NumberField

variable {L} [Field L] [NumberField L] [IsGalois ℚ L]

open Ideal in
omit [IsGalois ℚ L] in
/-- Every prime above a completely split rational prime has that absolute norm, and the rational prime avoids the discriminant. -/
theorem abs_norm_eq_and_discr_of_split {P} (hP : P ∈ completelySplitPrimeSet L) {𝔓}
    (hPrimeSupportCondition : 𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L)) :
    absNorm 𝔓 = P ∧ ¬ (P : ℤ) ∣ discr L := by
  obtain ⟨hPp, h1⟩ := hP
  unfold arithmeticFrobeniusShare at h1
  split_ifs at h1 with hc
  swap
  · exact absurd h1 zero_ne_one
  refine ⟨?_, hc.2⟩
  have hB :=
    (finite_primes_over_int_span (L := L) P).to_subtype
  have hSideCondition : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ (span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    exact zero_ne_one h1
  rw [div_eq_one_iff_eq hSideCondition, Nat.cast_inj] at h1
  let f : {Q : Ideal (𝓞 L) // Q ∈ (span {(P : ℤ)}).primesOver (𝓞 L) ∧
      IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) Q} →
      {Q : Ideal (𝓞 L) // Q ∈ (span {(P : ℤ)}).primesOver (𝓞 L)} := fun Q ↦ ⟨Q.1, Q.2.1⟩
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (by
    have := congrArg (fun Q ↦ Q.1) hab
    simpa [f] using this)
  obtain ⟨a, ha⟩ := (hf.bijective_of_nat_card_le h1.ge).2 ⟨𝔓, hPrimeSupportCondition⟩
  have ha' := congrArg Subtype.val ha
  have hF := a.2.2
  rw [ha'] at hF
  exact (is_arith_frob_one_iff_abs_norm_eq hPp hPrimeSupportCondition).1 hF

omit [IsGalois ℚ L] in
theorem exists_residue_hom_with_kernel {P : ℕ} [hPf : Fact P.Prime] {𝔓}
    (hPrimeSupportCondition : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  have hP := hPf.out
  have hmax := is_maximal_of_mem_primes_over_prime hP hPrimeSupportCondition
  have := finite_quotient_of_mem_primes_over hP hPrimeSupportCondition
  let := Ideal.Quotient.field 𝔓
  have hPrimeCastMemResidueIdeal : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have := hPrimeSupportCondition.2
    have h := Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})
    have hm : (P : ℤ) ∈ 𝔓.under ℤ := by rw [← h]; exact Ideal.subset_span rfl
    simpa [Ideal.under, Ideal.mem_comap] using hm
  have : CharP (𝓞 L ⧸ 𝔓) P := by
    refine (CharP.charP_iff_prime_eq_zero hP).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simpa using hPrimeCastMemResidueIdeal
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  let j := IsAlgClosed.lift (R := ZMod P) (S := 𝓞 L ⧸ 𝔓) (M := AlgebraicClosure (ZMod P))
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk 𝔓), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ j.toRingHom.injective,
    Ideal.Quotient.eq_zero_iff_mem]

open RingHom Field Finset in
/-- Computes a Frobenius share by counting compatible residue homomorphisms and dividing by the field degree. -/
theorem frob_share_eq_card_homs_div_finrank {P : ℕ} [Fact P.Prime] (hd : ¬ (P : ℤ) ∣ discr L)
    (σ : L ≃ₐ[ℚ] L) :
    arithmeticFrobeniusShare L σ P =
      (Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P} : ℝ) /
        Module.finrank ℚ L := by
  classical
  have hP : P.Prime := Fact.out
  let stableModel := (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)
  let T := {Q : Ideal (𝓞 L) // Q ∈ stableModel ∧ IsArithFrobAt ℤ σ Q}
  let S := {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P}
  have hKernelCondition : ∀ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), ker ι ∈ stableModel := fun ι ↦
    ⟨(residue_kernel_maximal_lies_over P ι).1.isPrime, (residue_kernel_maximal_lies_over P ι).2⟩
  let g : S → T := fun ι ↦
    ⟨ker ι.1, hKernelCondition ι.1, (residue_frob_iff_is_arith_frob P ι.1 σ).1 ι.2⟩
  have hFiberCardOrComparison : ∀ Q : T, Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ ∧
      Finite {ι : S // g ι = Q} := by
    intro Q
    obtain ⟨ι₀, hChosenResidueKernel⟩ := exists_residue_hom_with_kernel (L := L) Q.2.1
    let e : {ι : S // g ι = Q} ≃
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | ker ι = ker ι₀} :=
      { toFun := fun ι ↦ ⟨ι.1.1, by
          have h := congrArg Subtype.val ι.2
          simp only [g] at h
          change ker ι.1.1 = ker ι₀
          rw [h, hChosenResidueKernel]⟩
        invFun := fun ι ↦ ⟨⟨ι.1, (residue_frob_iff_is_arith_frob P ι.1 σ).2 (by
            have h : ker ι.1 = Q.1 := by rw [ι.2, hChosenResidueKernel]
            rw [h]; exact Q.2.2)⟩, Subtype.ext (by
            change ker ι.1 = Q.1
            rw [ι.2, hChosenResidueKernel])⟩
        left_inv := fun ι ↦ rfl
        right_inv := fun ι ↦ rfl }
    have hinj := iterate_frobenius_residue_injective P ι₀
    have hScaledSetEquality := residue_homs_same_kernel_eq_frob_orbit P ι₀
    have hcard : Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ := by
      rw [Nat.card_congr e, hScaledSetEquality, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_fin, hChosenResidueKernel]
    refine ⟨hcard, ?_⟩
    have : Finite (Set.range (fun i : Fin ((ker ι₀).inertiaDeg ℤ) ↦
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀)) := Set.finite_range _
    rw [← hScaledSetEquality] at this
    exact Finite.of_equiv _ e.symm
  have hTfin : Finite T :=
    ((finite_primes_over_int_span (L := L) P).subset fun Q hQ ↦ hQ.1).to_subtype
  have := Fintype.ofFinite T
  have := fun Q ↦ (hFiberCardOrComparison Q).2
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    exact sum_congr rfl fun Q _ ↦ (hFiberCardOrComparison Q).1
  have hg : ∀ Q : T, Nat.card {Q : Ideal (𝓞 L) // Q ∈ stableModel} * Q.1.inertiaDeg ℤ =
      Module.finrank ℚ L := fun Q ↦ card_primes_mul_inertia_deg_eq_finrank hP hd Q.2.1
  have hmul : Nat.card S * Nat.card {Q : Ideal (𝓞 L) // Q ∈ stableModel} =
      Nat.card T * Module.finrank ℚ L := by
    rw [hS, sum_mul]
    calc ∑ Q : T, Q.1.inertiaDeg ℤ * Nat.card {Q : Ideal (𝓞 L) // Q ∈ stableModel}
        = ∑ _Q : T, Module.finrank ℚ L :=
          sum_congr rfl fun Q _ ↦ by rw [mul_comm]; exact hg Q
      _ = Nat.card T * Module.finrank ℚ L := by
          rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hB : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ stableModel} : ℝ) ≠ 0 := by
    exact_mod_cast card_primes_over_prime_ne_zero hP
  have hDenominatorCondition : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  unfold arithmeticFrobeniusShare
  simp only [hP, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [div_eq_div_iff hB hDenominatorCondition]
  exact_mod_cast (by rw [mul_comm (Nat.card T)] at hmul; linarith [hmul] : _ = _)

end ShuktaAnalysis
namespace ShuktaAnalysis

open NumberField

variable {L} [Field L] [NumberField L]

open Ideal in
omit [NumberField L] in
theorem nat_cast_mem_ideal_of_dvd_span {𝔪} {m : ℕ}
    (h : 𝔪 ∣ span {(m : 𝓞 L)}) : (m : 𝓞 L) ∈ 𝔪 :=
  le_of_dvd h (subset_span rfl)

open Ideal in
theorem nat_cast_not_mem_prime_over_of_lt {Q m : ℕ} (hQ : Q.Prime) {𝔓}
    (hPrimeSupportCondition : 𝔓 ∈ (span {(Q : ℤ)}).primesOver (𝓞 L)) (hm : 0 < m) (hMatrixOrIndexCompatibility : m < Q) :
    (m : 𝓞 L) ∉ 𝔓 := by
  intro hmem
  have := hPrimeSupportCondition.2
  have h := over_def 𝔓 (span {(Q : ℤ)})
  have hu : (m : ℤ) ∈ 𝔓.under ℤ := by
    rw [under, mem_comap, map_natCast]
    exact hmem
  rw [← h, mem_span_singleton] at hu
  have := Int.le_of_dvd (by exact_mod_cast hm) hu
  omega

open Ideal in
variable (L) in
/-- Each split prime has a prime ideal whose product with a bounded ideal has a generator of comparable size in every embedding. -/
theorem exists_balanced_split_prime_generator [IsGalois ℚ L] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P ∈ completelySplitPrimeSet L, ∃ (𝔓 𝔪 : Ideal (𝓞 L)) (π : 𝓞 L),
      𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L) ∧ absNorm 𝔓 = P ∧
      span {π} = 𝔓 * 𝔪 ∧ absNorm 𝔪 ≤ ⌊C⌋₊ ∧
      𝔪 ∣ span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} ∧
      ∀ σ : L →+* ℂ, c * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
        ‖σ (π : L)‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, C, hc, hC, h⟩ := Field.exists_balanced_ideal_element_factor L
  refine ⟨c, C, hc, hC, fun P hP ↦ ?_⟩
  have hPp := hP.1
  have := int_span_nat_prime_is_maximal hPp
  obtain ⟨𝔓, hPrimeSupportCondition⟩ : ((span {(P : ℤ)}).primesOver (𝓞 L)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have hn := (abs_norm_eq_and_discr_of_split hP hPrimeSupportCondition).1
  obtain ⟨π, -, -, hσ, 𝔪, hSpanningFamily, hnorm, hdvd⟩ := h 𝔓 (ne_bot_of_mem_primes_over_prime hPp hPrimeSupportCondition)
  refine ⟨𝔓, 𝔪, π, hPrimeSupportCondition, hn, hSpanningFamily, Nat.le_floor hnorm, hdvd, fun σ ↦ ?_⟩
  rw [← hn]
  exact hσ σ

end ShuktaAnalysis
namespace ShuktaAnalysis.HasShortIntervalPrimeSupport

open NumberField

variable {L} [Field L] [NumberField L]

open Ideal in
theorem generator_mem_prime_of_span_eq_mul {𝔓 𝔪} {π : 𝓞 L} (h : span {π} = 𝔓 * 𝔪) :
    π ∈ 𝔓 := by
  have hle := h ▸ (mul_le_left : 𝔓 * 𝔪 ≤ 𝔓)
  exact (span_singleton_le_iff_mem 𝔓).mp hle

open Ideal in
/-- When the bounded auxiliary ideal divides an integer below the rational prime, the product generator has prime ideal valuation one. -/
theorem generator_not_mem_prime_sq {P m₀ : ℕ} (hP : P.Prime) (hm : 0 < m₀) (hInterpolationLevel : m₀ < P)
    {𝔓 𝔪} {π} (hPrimeSupportCondition : 𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L))
    (h : span {π} = 𝔓 * 𝔪) (hPrincipalIdealEqMulOfDvd : 𝔪 ∣ span {(m₀ : 𝓞 L)}) : π ∉ 𝔓 ^ 2 := by
  intro hπ
  have hSideCondition := ne_bot_of_mem_primes_over_prime hP hPrimeSupportCondition
  have h1 : 𝔓 ^ 2 ∣ 𝔓 * 𝔪 := by
    rw [dvd_iff_le, ← h, span_le, Set.singleton_subset_iff]
    exact hπ
  rw [pow_two, mul_dvd_mul_iff_left hSideCondition] at h1
  exact nat_cast_not_mem_prime_over_of_lt hP hPrimeSupportCondition hm hInterpolationLevel (le_of_dvd h1 (nat_cast_mem_ideal_of_dvd_span hPrincipalIdealEqMulOfDvd))

open Ideal in
/-- A generator for the other prime ideal times a bounded auxiliary ideal avoids the chosen prime ideal over a distinct rational prime. -/
theorem other_prime_generator_not_mem {P Q m₀ : ℕ} (hP : P.Prime) (hQ : Q.Prime) (hm : 0 < m₀)
    (hInterpolationLevel : m₀ < P) (hPQ : P ≠ Q) {𝔓 𝔔 𝔪 : Ideal (𝓞 L)} {H}
    (hPrimeSupportCondition : 𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L)) (hFirstPrimeIdealNorm : absNorm 𝔓 = P)
    (hPrimeOverMembershipOrPrimality : 𝔔.IsPrime) (hOtherPrimeIdealNorm : absNorm 𝔔 = Q) (h : span {H} = 𝔔 * 𝔪)
    (hPrincipalIdealEqMulOfDvd : 𝔪 ∣ span {(m₀ : 𝓞 L)}) : H ∉ 𝔓 := by
  intro hH
  have hp := hPrimeSupportCondition.1
  have hle : 𝔔 * 𝔪 ≤ 𝔓 := by
    rw [← h, span_le, Set.singleton_subset_iff]
    exact hH
  rcases hp.mul_le.mp hle with h1 | h1
  · have hWeightNonnegative : 𝔔 ≠ ⊥ := by
      rintro rfl
      rw [absNorm_bot] at hOtherPrimeIdealNorm
      exact hQ.ne_zero hOtherPrimeIdealNorm.symm
    have heq := (hPrimeOverMembershipOrPrimality.isMaximal hWeightNonnegative).eq_of_le hp.ne_top h1
    rw [heq, hFirstPrimeIdealNorm] at hOtherPrimeIdealNorm
    exact hPQ hOtherPrimeIdealNorm
  · exact nat_cast_not_mem_prime_over_of_lt hP hPrimeSupportCondition hm hInterpolationLevel (h1 (nat_cast_mem_ideal_of_dvd_span hPrincipalIdealEqMulOfDvd))

open Ideal in
theorem generator_dvd_modulus_mul_of_mem {m₀ : ℕ} {𝔔 𝔪} {H}
    (h : span {H} = 𝔔 * 𝔪) (hPrincipalIdealEqMulOfDvd : 𝔪 ∣ span {(m₀ : 𝓞 L)}) :
    ∀ x ∈ 𝔔, H ∣ (m₀ : 𝓞 L) * x := by
  intro x hx
  rw [← mem_span_singleton, h, mul_comm 𝔔 𝔪]
  exact mul_mem_mul (nat_cast_mem_ideal_of_dvd_span hPrincipalIdealEqMulOfDvd) hx

/-- Congruent algebraic integers differ by a multiple of the modulus whose house is bounded by the scaled house of their difference. -/
theorem exists_small_quotient_of_residue_eq {m₀ : ℕ} (hm : 0 < m₀) {π H} {t}
    (hq : Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) π =
      Ideal.Quotient.mk (Ideal.span {(m₀ : 𝓞 L)}) H)
    (hh : house ((π - H : 𝓞 L) : L) ≤ m₀ * t) :
    ∃ w : 𝓞 L, π = H + m₀ * w ∧ house (w : L) ≤ t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, by rw [← hw]; ring, ?_⟩
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  have ht := (mul_nonneg_iff_of_pos_left hm').mp ((house_nonneg _).trans hh)
  rw [house_le_iff_all_embedding_norms ht]
  intro φ
  have h2 := (house_le_iff_all_embedding_norms (by positivity)).mp hh φ
  rw [hw] at h2
  push_cast at h2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hm'

end ShuktaAnalysis.HasShortIntervalPrimeSupport
namespace ShuktaAnalysis

open Filter NumberField HasShortIntervalPrimeSupport


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

open Module in
/-- Specifies a base split prime ideal, a controlled generator, and nearby split primes with small perturbations of valuation one. -/
def IsShortSplitPrimeCluster (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ completelySplitPrimeSet L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ completelySplitPrimeSet L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

open Ideal Module Fintype in
/-- Eventually a short split prime cluster admits controlled generators and perturbations, with logarithmic mass bounded below by its relative width to dimension plus one. -/
theorem exists_short_split_prime_cluster {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          IsShortSplitPrimeCluster L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := finrank ℚ L with hFieldDegreeDef
  have hd : 0 < d := finrank_pos
  obtain ⟨cg, gBound, hcg, hGBound, hgen⟩ := exists_balanced_split_prime_generator L
  set m₀ : ℕ := Nat.factorial ⌈gBound⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! selectedPrimeIdeals selectedAuxiliaryIdeals selectedPrimeGenerators hGeneratedFamilyBound using hgen
  have hSideCondition : span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ span {(m₀ : 𝓞 L)}) := finiteQuotientOfFreeOfNeBot _ hSideCondition
  letI : Fintype (𝓞 L ⧸ span {(m₀ : 𝓞 L)}) := ofFinite _
  set q : ℕ := card (𝓞 L ⧸ span {(m₀ : 𝓞 L)}) with hq
  have hScalarSignOrAnnihilation : 0 < q := card_pos
  set K : ℝ := q * (3 * (8 * gBound / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, hCharacterizingCondition⟩ := exists_split_prime_dyadic_log_mass L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) gBound with hC
  have hFourBoxConstantDivMassLe : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hInvGeneratorLowerLeConstant : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hHighParameterDominates : gBound ≤ C := le_max_right _ _
  have hGrowthOrNonneg := lt_of_lt_of_le hGBound hHighParameterDominates
  refine ⟨B + 1, C, m₀, hGrowthOrNonneg, hm, ?_⟩
  filter_upwards [hCharacterizingCondition, eventually_log_le_short_window_mass hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx log_node_abs_le_sq hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, hPowerLeInitialDyadicStart, hInitialDyadicWindowLePower, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have window_error_nonneg := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have hWindowStartNonneg := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hPowerLeInitialDyadicStart
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈gBound * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ completelySplitPrimeSet L) with hT
  have hTm : ∀ P ∈ T, P ∈ completelySplitPrimeSet L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P ↦
    (Quotient.mk _ (selectedPrimeGenerators P), infinitePlaceCell s ((selectedPrimeGenerators P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hNormOrOrbitWitness
  set keys := (Finset.univ : Finset (𝓞 L ⧸ span {(m₀ : 𝓞 L)})) ×ˢ
    (infinitePlaceGrid (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with hClusterBucketIndexSetDef
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have hWeightOrCoordinateFormula := hGeneratedFamilyBound P hPs
    have hh : house ((selectedPrimeGenerators P : 𝓞 L) : L) ≤ gBound * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [house_le_iff_all_embedding_norms (by positivity)]
      intro σ
      refine (hWeightOrCoordinateFormula.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have hConvolutionClosed := infinite_place_cell_mem_grid (R := gBound * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [hClusterBucketIndexSetDef, hNormOrOrbitWitness]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨hConvolutionClosed, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) window_error_nonneg]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [hClusterBucketIndexSetDef, Finset.card_product, Finset.card_product, Finset.card_univ, card_infinite_place_grid_le,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact short_interval_box_count_le hd hm hGBound.le window_error_nonneg hζ1 hWindowStartNonneg
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have hWitnessSecondCondition : 0 < b := by rw [hb]; positivity
  have hBucketPrimeSetNonempty : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc hWindowStartNonneg]
  have hBucketLogMassLower : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ hBucketPrimeSetNonempty.choose_spec⟩ hBucketLogMassLower
  set F := T.filter (fun P ↦ key P = y) with hF
  have hSelectedClusterNonempty : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' hSelectedClusterNonempty with hPlaceScaleFamilyDef
  have hLevelWitnessProperty := F.min'_mem hSelectedClusterNonempty
  have hSecondCoordinateControl := (Finset.mem_filter.mp hLevelWitnessProperty).1
  have hFixedFirst := (Finset.mem_filter.mp hLevelWitnessProperty).2
  obtain ⟨hTargetCompatibility, hWindowStartLeY, hSecondLowerBound⟩ := hTm Y hSecondCoordinateControl
  obtain ⟨hBasePrimeLiesOver, hDigitCountMulLogYLe, hBaseGeneratorSpanEq, -, hBaseAuxIdealDvdModulus, hShiftsTranslateCoordinate⟩ := hGeneratedFamilyBound Y hTargetCompatibility
  have center_le_prime := hTargetCompatibility.1
  have hPowerLeClusterStart := hPowerLeInitialDyadicStart.trans hWindowStartLeY
  have hModLeQ2 : m₀ < Y := by exact_mod_cast hxm.trans_le hPowerLeClusterStart
  refine ⟨Y, F.erase Y, selectedPrimeIdeals Y, selectedPrimeGenerators Y, selectedPrimeIdeals, hPowerLeClusterStart, ?_, hModLeQ2,
    ⟨hBasePrimeLiesOver.1, hDigitCountMulLogYLe, hTargetCompatibility, generator_dvd_modulus_mul_of_mem hBaseGeneratorSpanEq hBaseAuxIdealDvdModulus, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := hSecondLowerBound
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := hShiftsTranslateCoordinate φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (selectedPrimeGenerators Y : L)‖ := mul_le_mul hInvGeneratorLowerLeConstant h1 (by positivity) hGrowthOrNonneg.le
    · exact h2.trans (mul_le_mul_of_nonneg_right hHighParameterDominates (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨hWindowBaseLtPrime, hPairLineF⟩ := hP
    have hApproximationBound := (Finset.mem_filter.mp hPairLineF).1
    have hExtensionCompatibility := (Finset.mem_filter.mp hPairLineF).2
    obtain ⟨hPs, hWindowStartLtPrime, hP2⟩ := hTm P hApproximationBound
    obtain ⟨hClusterPrimeLiesOver, hDepthLogPrimeBudget, hClusterGeneratorSpanEq, -, hClusterAuxIdealDvdModulus, -⟩ := hGeneratedFamilyBound P hPs
    have hPp := hPs.1
    have hImageMonotone : Y < P := lt_of_le_of_ne (F.min'_le P hPairLineF) (Ne.symm hWindowBaseLtPrime)
    have hInterpolationLevel : m₀ < P := hModLeQ2.trans hImageMonotone
    have hSecondaryComparison := hExtensionCompatibility.trans hFixedFirst.symm
    simp only [hNormOrOrbitWitness, Prod.mk.injEq] at hSecondaryComparison
    obtain ⟨hLowerEndpoint, hUpperEndpoint, hq3⟩ := hSecondaryComparison
    refine ⟨hPs, hImageMonotone, ?_, hClusterPrimeLiesOver,
      other_prime_generator_not_mem hPp center_le_prime hm hInterpolationLevel hWindowBaseLtPrime hClusterPrimeLiesOver hDepthLogPrimeBudget hBasePrimeLiesOver.1 hDigitCountMulLogYLe hBaseGeneratorSpanEq hBaseAuxIdealDvdModulus, ?_⟩
    · have hRelativeWindowLengthPos : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have hFirstDerivedBound : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ hRelativeWindowLengthPos, add_mul, div_mul_cancel₀ _ hRelativeWindowLengthPos.ne', one_mul] at hFirstDerivedBound
      nlinarith
    · have hh : house (((selectedPrimeGenerators P - selectedPrimeGenerators Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := house_sub_le_of_same_arch_cell hs0 hUpperEndpoint
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, hUnitIterateGap⟩ := exists_small_quotient_of_residue_eq hm hLowerEndpoint hh
      refine ⟨w, hUnitIterateGap.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact generator_mem_prime_of_span_eq_mul hClusterGeneratorSpanEq
      · rw [← hw]
        exact generator_not_mem_prime_sq hPp hm hInterpolationLevel hClusterPrimeLiesOver hClusterGeneratorSpanEq hClusterAuxIdealDvdModulus
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ hLevelWitnessProperty
    have hLambdaPowerLeY : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast center_le_prime.pos) hSecondLowerBound
    have hl := log_node_abs_le_sq Y₀ ζ hPowerLeInitialDyadicStart hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ hGrowthOrNonneg]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left hFourBoxConstantDivMassLe (by linarith)
    linarith

end ShuktaAnalysis
end
end
