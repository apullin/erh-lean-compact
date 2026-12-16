import Mathlib
import HeckeArtin.Theta.ArchimedeanSetup
import HeckeArtin.Theta.MellinContinuation
import HeckeArtin.Theta.PoissonDuality
import HeckeArtin.RayCharacters

/-! Reindexes ideal-class sums as cone series and uses trace duality to prove the completed Dedekind zeta functional equation. -/

section
namespace HeckeAnalysis

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]


private lemma real_place_sign_mul_self r : realPlaceSign r * realPlaceSign r = 1 := by
  unfold realPlaceSign
  split_ifs <;> norm_num



theorem real_place_sign_product_mul_self A {x : K} (hx : x ≠ 0) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  unfold realPlaceSignProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ real_place_sign_mul_self _


theorem real_place_sign_product_empty x : realPlaceSignProduct (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [realPlaceSignProduct]

open Ideal Classical in
/-- Combines the value on a principal ideal with its real sign factor, with a modulus-dependent value at zero. -/
noncomputable def heckeIntegerWeight (c : HeckeRayCharacter K) a :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * realPlaceSignProduct c.ramifiedRealPlaces (a : K)



omit [NumberField K] in
private theorem coe_ringOfIntegers_ne_zero {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha




open Ideal Classical in
theorem hecke_span_eq_integer_weight_mul_sign (c : HeckeRayCharacter K) {a} (ha : a ≠ 0) :
    c.toFun (span {a}) = heckeIntegerWeight c a * realPlaceSignProduct c.ramifiedRealPlaces (a : K) := by
  simp only [heckeIntegerWeight, if_neg ha]
  rw [mul_assoc, real_place_sign_product_mul_self _ (coe_ringOfIntegers_ne_zero ha), mul_one]

open Classical in
/-- Extends the integer Hecke weight by zero to the field and divides its integral values by the character value on the chosen ideal. -/
noncomputable def normalizedHeckeWeight (c : HeckeRayCharacter K) (J : Ideal (𝓞 K)) x :=
  if h : ∃ a : 𝓞 K, (a : K) = x then heckeIntegerWeight c h.choose / c.toFun J else 0

theorem normalized_hecke_weight_apply_coe (c : HeckeRayCharacter K) J (a : 𝓞 K) :
    normalizedHeckeWeight c J (a : K) = heckeIntegerWeight c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb := RingOfIntegers.ext h.choose_spec
  unfold normalizedHeckeWeight
  rw [dite_eq_left h, hb]




private theorem tsum_prod_fst_eq_card_mul {Y T : Type*} [Finite T] [Nonempty T] (g : Y → ℂ) :
    ∑' q : Y × T, g q.1 = (Nat.card T : ℂ) * ∑' y, g y := by
  classical
  have := Fintype.ofFinite T
  by_cases hg : Summable g
  · have h : HasSum (fun q : Y × T ↦ g q.1) (∑ _t : T, ∑' y, g y) := by
      have e : (fun q : Y × T ↦ g q.1) = fun q ↦ ∑ t : T, (if q.2 = t then g q.1 else 0) := by
        funext q
        simp
      rw [e]
      refine hasSum_sum fun t _ ↦ ?_
      have hinj : Function.Injective (fun y : Y ↦ (y, t)) := fun a b h ↦ (Prod.mk.inj h).1
      rw [← hinj.hasSum_iff]
      · have e2 : ((fun q : Y × T ↦ if q.2 = t then g q.1 else 0) ∘ fun y ↦ (y, t)) = g := by
          funext y
          simp
        rw [e2]
        exact hg.hasSum
      · rintro ⟨y, t'⟩ hq
        have ht : t' ≠ t := by
          rintro rfl
          exact hq ⟨y, rfl⟩
        simp [ht]
    rw [h.tsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · obtain ⟨t⟩ := ‹Nonempty T›
    have hn : ¬ Summable (fun q : Y × T ↦ g q.1) := by
      intro h
      exact hg (h.comp_injective (i := fun y : Y ↦ (y, t)) (fun a b h ↦ (Prod.mk.inj h).1))
    rw [tsum_eq_zero_of_not_summable hn, tsum_eq_zero_of_not_summable hg, mul_zero]

open mixedEmbedding mixedEmbedding.fundamentalCone in
/-- Sends an embedded integer in the cone to the corresponding element of the fractional ideal in the cone. -/
private noncomputable def integerConeToIdealCone (J : (Ideal (𝓞 K))⁰)
    (z : {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))}) :
    {x : K // x ∈ (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) ∧
      mixedEmbedding K x ∈ fundamentalCone K} :=
  ⟨((preimageOfMemIntegerSet z.1 : 𝓞 K) : K),
    (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).2 ⟨_, z.2, rfl⟩, by
      rw [mixedEmbedding_preimageOfMemIntegerSet]
      exact z.1.2.1⟩

open mixedEmbedding mixedEmbedding.fundamentalCone in
private theorem bijective_integer_cone_to_ideal (J : (Ideal (𝓞 K))⁰) :
    Function.Bijective (integerConeToIdealCone (K := K) J) := by
  constructor
  · intro z₁ z₂ h
    have h₀ := congrArg (mixedEmbedding K) (congrArg Subtype.val h)
    have h' : (z₁.1 : mixedSpace K) = z₂.1 := by
      simpa only [integerConeToIdealCone, mixedEmbedding_preimageOfMemIntegerSet] using h₀
    exact Subtype.ext (Subtype.ext h')
  · rintro ⟨x, hxJ, hxC⟩
    obtain ⟨x', hIntegralPreimageMem, hx'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).1 hxJ
    subst hx'
    have ha :=
      mem_integerSet.2 ⟨hxC, x', rfl⟩
    have hp := preimageOfMemIntegerSet_mixedEmbedding ha
    refine ⟨⟨⟨_, ha⟩, by rw [hp]; exact hIntegralPreimageMem⟩, ?_⟩
    apply Subtype.ext
    simp only [integerConeToIdealCone, hp]

open Equiv in
open mixedEmbedding mixedEmbedding.fundamentalCone in
/-- Identifies integral cone elements belonging to an ideal with its nonzero principal multiples paired with torsion units. -/
private noncomputable def conePrincipalIdealTorsionEquiv (J : (Ideal (𝓞 K))⁰) :
    {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} ×
        Units.torsion K :=
  (subtypeEquiv (integerSetEquiv K)
      (q := fun q ↦ (J : Ideal (𝓞 K)) ∣ ((q.1.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
      fun a ↦ by rw [integerSetEquiv_apply_fst, Ideal.dvd_span_singleton]).trans
    ((prodSubtypeFstEquivSubtypeProd
      (p := fun P : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val} ↦
        (J : Ideal (𝓞 K)) ∣ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))).trans
      (prodCongrLeft fun _ ↦
        (subtypeSubtypeEquivSubtypeInter
          (fun I : (Ideal (𝓞 K))⁰ ↦ Submodule.IsPrincipal (I : Ideal (𝓞 K)))
          (fun I ↦ (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)))).trans
        (subtypeEquivRight fun _ ↦ and_comm)))

open mixedEmbedding mixedEmbedding.fundamentalCone in
private theorem cone_principal_equiv_fst_eq_span (J : (Ideal (𝓞 K))⁰)
    (z : {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))}) :
    (((conePrincipalIdealTorsionEquiv J z).1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.span {(preimageOfMemIntegerSet z.1 : 𝓞 K)} := rfl

open Ideal in
open mixedEmbedding mixedEmbedding.fundamentalCone in
private theorem abs_field_norm_eq_span_absNorm (a : integerSet K) :
    |((Algebra.norm ℚ ((preimageOfMemIntegerSet a : 𝓞 K) : K) : ℚ) : ℝ)| =
      ((absNorm (span {(preimageOfMemIntegerSet a : 𝓞 K)}) : ℕ) : ℝ) := by
  rw [absNorm_span_singleton, ← Rat.cast_abs, ← mixedEmbedding.norm_eq_norm,
    mixedEmbedding_preimageOfMemIntegerSet, ← intNorm_coe]
  rfl

open Equiv in
/-- A cone Dirichlet sum whose weight factors through principal ideals equals the sum over principal multiples of the chosen ideal times the torsion order. -/
theorem cone_dirichlet_eq_principal_ideal_tsum (J : (Ideal (𝓞 K))⁰) (W : K → ℂ) (f : Ideal (𝓞 K) → ℂ)
    (hf : ∀ a : 𝓞 K, a ≠ 0 → W (a : K) = f (Ideal.span {a})) (s : ℂ) :
    fundamentalConeDirichletSum (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) W s =
      ((Units.torsionOrder K : ℕ) : ℂ) *
        ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
          f P * ((Ideal.absNorm (P : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  unfold fundamentalConeDirichletSum
  rw [← tsum_eq (ofBijective _ (bijective_integer_cone_to_ideal J))]
  rw [← tsum_eq (conePrincipalIdealTorsionEquiv J).symm]
  rw [Units.torsionOrder, ← tsum_prod_fst_eq_card_mul]
  refine tsum_congr fun q ↦ ?_
  set z := (conePrincipalIdealTorsionEquiv J).symm q with hz
  have hq : q = conePrincipalIdealTorsionEquiv J z := by rw [hz, apply_symm_apply]
  rw [hq, cone_principal_equiv_fst_eq_span]
  simp only [ofBijective_apply, integerConeToIdealCone]
  rw [hf _ (nonZeroDivisors.coe_ne_zero _), abs_field_norm_eq_span_absNorm, ofReal_natCast]

open ClassGroup in
/-- Multiplication by a fixed nonzero ideal reindexes the ideals in the inverse class as its nonzero principal multiples. -/
theorem tsum_inverse_class_eq_principal_mul J (g : Ideal (𝓞 K) → ℂ) :
    ∑' I : {I : (Ideal (𝓞 K))⁰ // mk0 I = (mk0 J)⁻¹},
        g ((I : Ideal (𝓞 K)) * J) =
      ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal}, g P := by
  classical
  let e : {I : (Ideal (𝓞 K))⁰ // mk0 I = (mk0 J)⁻¹} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} :=
    (((Equiv.dvd J).subtypeEquiv
      (p := fun I : (Ideal (𝓞 K))⁰ ↦ mk0 I = (mk0 J)⁻¹)
      (q := fun P : {P : (Ideal (𝓞 K))⁰ // J ∣ P} ↦ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)).IsPrincipal)
      (fun I ↦ by
        show _ ↔ (((J * I : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K)).IsPrincipal
        rw [← mk0_eq_one_iff (SetLike.coe_mem _), Subtype.coe_eta, _root_.map_mul]
        constructor
        · intro h
          rw [h, mul_inv_cancel]
        · intro h
          exact eq_inv_of_mul_eq_one_right h)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun P : (Ideal (𝓞 K))⁰ ↦ J ∣ P)
        (fun P ↦ (P : Ideal (𝓞 K)).IsPrincipal))).trans
      (Equiv.subtypeEquivRight (fun P ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]))
  rw [← e.tsum_eq (fun P ↦ g P)]
  congr 1
  funext I
  show g ((I : Ideal (𝓞 K)) * J) = g (((J * I.1 : (Ideal (𝓞 K))⁰)) : Ideal (𝓞 K))
  rw [Submonoid.coe_mul, mul_comm]

open Ideal in
private lemma finite_nonzero_ideal_norm_fiber (K : Type*) [Field K] [NumberField K] n :
    Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} := by
  have := (finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  refine Finite.of_injective
    (fun x ↦ (⟨x.1.1, x.2⟩ : {J : Ideal (𝓞 K) | absNorm J = n})) ?_
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  exact h'

private lemma isEmpty_ideal_norm_fiber_at_zero (K : Type*) [Field K] [NumberField K] :
    IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = 0} := by
  refine ⟨fun x ↦ ?_⟩
  have h1 := Ideal.absNorm_eq_zero_iff.1 x.2
  have h2 := mem_nonZeroDivisors_iff_ne_zero.1 x.1.2
  exact h2 (by rw [h1]; rfl)

open Ideal in
/-- Identifies the fiber of a nonzero ideal norm with the corresponding fiber restricted to nonzero ideals. -/
private def idealNormFiberEquiv (K : Type*) [Field K] [NumberField K] n (hn : n ≠ 0) :
    {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} ≃
      {J : Ideal (𝓞 K) // absNorm J = n} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, mem_nonZeroDivisors_iff_ne_zero.2 fun h ↦ hn (by
    rw [← y.2, absNorm_eq_zero_iff]; exact h)⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Ideal LSeries Fintype in
private lemma tsum_ideal_norm_fiber_eq_lseries_term K [Field K] [NumberField K] (h : Ideal (𝓞 K) → ℂ) (s : ℂ)
    (n : ℕ) :
    ∑' x : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
        h x.1 * ((absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
      term (fun m ↦ ∑ᶠ (I : Ideal (𝓞 K)) (_ : absNorm I = m), h I) s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := isEmpty_ideal_norm_fiber_at_zero K
    rw [tsum_empty, term_zero]
  have := finite_nonzero_ideal_norm_fiber K n
  have : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} :=
    ofFinite _
  have :=
    Finite.of_equiv _ (idealNormFiberEquiv K n hn)
  have : Fintype {J : Ideal (𝓞 K) // absNorm J = n} := ofFinite _
  rw [tsum_fintype, term_of_ne_zero hn, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype]
  have hx : ∀ x : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
      h x.1 * ((absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        h x.1 * (n : ℂ) ^ (-s) := fun x ↦ by rw [x.2]
  rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.sum_mul, cpow_neg, ← div_eq_mul_inv]
  congr 1
  exact sum_equiv (idealNormFiberEquiv K n hn) _ _ fun _ ↦ rfl

open Ideal Finset in
private lemma norm_hecke_fiber_sum_le_zeta_term K [Field K] [NumberField K] (c : HeckeRayCharacter K) s
    n :
    ∑' x : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
        ‖c.toFun x.1 * ((absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖LSeries.term (fun m ↦ (Nat.card {J : Ideal (𝓞 K) // absNorm J = m} : ℂ)) s n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := isEmpty_ideal_norm_fiber_at_zero K
    rw [tsum_empty]
    exact norm_nonneg _
  have := finite_nonzero_ideal_norm_fiber K n
  have : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofFinite _
  rw [tsum_fintype, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  calc ∑ x : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
        ‖c.toFun x.1 * ((absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)‖
      ≤ ∑ _x : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
          (n : ℝ) ^ (-s.re) := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [norm_mul, x.2, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
        exact mul_le_of_le_one_left (by positivity) (c.norm_le_one _)
    _ = (Nat.card {J : Ideal (𝓞 K) // absNorm J = n} : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_congr (idealNormFiberEquiv K n hn)]
    _ = ‖(Nat.card {J : Ideal (𝓞 K) // absNorm J = n} : ℂ)‖ / (n : ℝ) ^ s.re := by
        rw [norm_natCast, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

/-- The character-weighted inverse norm powers over nonzero ideals are summable to the right of one. -/
theorem summable_hecke_ideal_terms (c : HeckeRayCharacter K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : (Ideal (𝓞 K))⁰ ↦
      c.toFun I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  apply Summable.of_norm
  rw [← (Equiv.sigmaFiberEquiv
    (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦ ?_, ?_⟩
  · have := finite_nonzero_ideal_norm_fiber K n
    exact Summable.of_finite
  · exact Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_hecke_fiber_sum_le_zeta_term K c s n) (DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) hs).norm

open Ideal in
/-- The Hecke L-function is the sum of character-weighted inverse ideal norm powers to the right of one. -/
theorem hecke_lfunction_eq_tsum_ideals (c : HeckeRayCharacter K) {s : ℂ} (hs : 1 < s.re) :
    c.heckeLFunction s = ∑' I : (Ideal (𝓞 K))⁰,
      c.toFun I * ((absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  have key : (∑' I : (Ideal (𝓞 K))⁰,
      c.toFun I * ((absNorm (I : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s)) =
      ∑' n : ℕ, ∑' x : {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n},
        c.toFun x.1 * ((absNorm (x.1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
    rw [← (Equiv.sigmaFiberEquiv
      (fun I : (Ideal (𝓞 K))⁰ ↦ absNorm (I : Ideal (𝓞 K)))).tsum_eq]
    exact Summable.tsum_sigma' (fun n ↦ by have := finite_nonzero_ideal_norm_fiber K n; exact Summable.of_finite)
      ((Equiv.sigmaFiberEquiv _).summable_iff.2 (summable_hecke_ideal_terms c hs))
  rw [key, HeckeRayCharacter.heckeLFunction, LSeries]
  exact tsum_congr fun n ↦ (tsum_ideal_norm_fiber_eq_lseries_term K c.toFun s n).symm

open ClassGroup in
/-- A summable family over nonzero ideals decomposes into a finite sum over the ideal classes. -/
theorem tsum_ideals_eq_sum_class_group {f : (Ideal (𝓞 K))⁰ → ℂ} (hf : Summable f) :
    ∑' I, f I = ∑ C : ClassGroup (𝓞 K),
      ∑' I : {I : (Ideal (𝓞 K))⁰ // mk0 I = C}, f I := by
  classical
  let e : (Σ C : ClassGroup (𝓞 K), {I : (Ideal (𝓞 K))⁰ // mk0 I = C}) ≃
      (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv (fun I ↦ mk0 I)
  have hs : Summable fun p ↦ f (e p) := (e.summable_iff).mpr hf
  have h1 : ∀ C : ClassGroup (𝓞 K),
      Summable fun I : {I : (Ideal (𝓞 K))⁰ // mk0 I = C} ↦ f I :=
    fun C ↦ hf.comp_injective Subtype.val_injective
  rw [← e.tsum_eq, Summable.tsum_sigma' h1 hs, tsum_fintype]
  rfl

open Ideal ClassGroup Nat in
/-- Coprime representatives of ideal classes express the Hecke L-function as a finite sum of normalized cone Dirichlet series. -/
theorem hecke_lfunction_eq_sum_cone_series (c : HeckeRayCharacter K) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (shift_scale_tendsto_atTop : Function.Bijective fun i ↦ mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) {s} (hs : 1 < s.re) :
    c.heckeLFunction s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
      ∑ i, ((absNorm (J i : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
        fundamentalConeDirichletSum (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ normalizedHeckeWeight c (J i) x * realPlaceSignProduct c.ramifiedRealPlaces x) s := by
  classical
  set w : ℂ := ((Units.torsionOrder K : ℕ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, cast_ne_zero]
    exact card_pos.ne'
  set g : Ideal (𝓞 K) → ℂ := fun P ↦ c.toFun P * ((absNorm P : ℕ) : ℂ) ^ (-s) with hg
  have key : ∀ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) c.modulus →
      ∑' I : {I : (Ideal (𝓞 K))⁰ // mk0 I = (mk0 J)⁻¹},
          c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        w⁻¹ * (((absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
          fundamentalConeDirichletSum (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
            (fun x ↦ normalizedHeckeWeight c J x * realPlaceSignProduct c.ramifiedRealPlaces x) s) := by
    intro J hRepresentativeCoprime
    have hIdealNeBot := nonZeroDivisors.coe_ne_zero J
    have hHeckeValueNeZero := fun h ↦ ((c.eq_zero_iff _ hIdealNeBot).1 h) hRepresentativeCoprime
    have hRepNormCondition : ((absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ≠ 0 := by
      rw [cast_ne_zero]
      exact fun h ↦ hIdealNeBot (absNorm_eq_zero_iff.1 h)
    have hRepNormCpowNeZero : ((absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ hRepNormCondition h.1
    have hPointwiseTermControl : ∀ I : {I : (Ideal (𝓞 K))⁰ // mk0 I = (mk0 J)⁻¹},
        c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
          (((absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s * (c.toFun J)⁻¹) *
            g (((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * J) := by
      intro I
      simp only [hg]
      rw [map_mul absNorm, cast_mul, natCast_mul_natCast_cpow, c.map_mul,
        cpow_neg ((absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ)]
      field_simp
    have hW : ∀ a : 𝓞 K, a ≠ 0 →
        (fun x ↦ normalizedHeckeWeight c J x * realPlaceSignProduct c.ramifiedRealPlaces x) (a : K) =
          (fun P ↦ c.toFun P / c.toFun J) (span {a}) := by
      intro a ha
      simp only
      rw [normalized_hecke_weight_apply_coe, hecke_span_eq_integer_weight_mul_sign c ha]
      ring
    rw [tsum_congr hPointwiseTermControl, tsum_mul_left, tsum_inverse_class_eq_principal_mul J g,
      cone_dirichlet_eq_principal_ideal_tsum J _ (fun P ↦ c.toFun P / c.toFun J) hW s]
    have hinner : ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
        c.toFun ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) / c.toFun J *
          ((absNorm ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        (c.toFun J)⁻¹ * ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
            g ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun P ↦ ?_
      simp only [hg]
      ring
    rw [hinner]
    field_simp
    rw [hw]
  rw [hecke_lfunction_eq_tsum_ideals c hs, tsum_ideals_eq_sum_class_group (summable_hecke_ideal_terms c hs)]
  let e : ι ≃ ClassGroup (𝓞 K) := (Equiv.ofBijective _ shift_scale_tendsto_atTop).trans (Equiv.inv _)
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact key (J i) (hcop i)

theorem trace_dual_set_eq_fractional_dual (J : FractionalIdeal (𝓞 K)⁰ K) (shift_scale_tendsto_atTop : J ≠ 0) :
    traceDualSet (J : Set K) = (FractionalIdeal.dual ℤ ℚ J : Set K) := by
  ext x
  rw [SetLike.mem_coe, FractionalIdeal.mem_dual shift_scale_tendsto_atTop]
  change (∀ a ∈ (J : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * x) = z) ↔ _
  simp only [SetLike.mem_coe, Algebra.traceForm_apply, RingHom.mem_range,
    eq_intCast, mul_comm x]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ eq_comm

open FractionalIdeal in
/-- The trace dual of a nonzero fractional ideal has norm equal to the inverse of the ideal norm times the absolute discriminant. -/
theorem absNorm_fractional_dual_eq_inv (J : FractionalIdeal (𝓞 K)⁰ K) (shift_scale_tendsto_atTop : J ≠ 0) :
    absNorm (dual ℤ ℚ J) =
      (absNorm J * |(discr K : ℚ)|)⁻¹ := by
  rw [dual_eq_mul_inv ℤ ℚ, map_mul, map_inv₀,
    ← inv_inv (dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
    ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
    coeIdeal_absNorm, absNorm_differentIdeal K, Nat.cast_natAbs, Int.cast_abs, mul_inv, mul_comm]

open Module in
/-- Scaling a set by a nonzero natural number transforms its cone Dirichlet sum by the inverse field norm power and the pulled-back weight. -/
theorem cone_dirichlet_sum_nat_mul_image S W {d : ℕ} (hd : d ≠ 0) s :
    fundamentalConeDirichletSum ((fun x ↦ (d : K) * x) '' S) W s =
      ((d : ℂ) ^ finrank ℚ K) ^ (-s) * fundamentalConeDirichletSum S (fun x ↦ W ((d : K) * x)) s := by
  classical
  have hCastScaleNeZero : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hEmbeddingScaleFormula : ∀ x : K, mixedEmbedding K ((d : K) * x) = (d : ℝ) • mixedEmbedding K x := by
    intro x
    rw [map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hcone : ∀ x : K, mixedEmbedding K ((d : K) * x) ∈ mixedEmbedding.fundamentalCone K ↔
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K := by
    intro x
    rw [hEmbeddingScaleFormula]
    exact mixedEmbedding.fundamentalCone.smul_mem_iff_mem (by exact_mod_cast hd)
  let e : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ≃
      {x : K // x ∈ (fun x ↦ (d : K) * x) '' S ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} :=
    { toFun := fun x ↦ ⟨(d : K) * x, ⟨x, x.2.1, rfl⟩, (hcone x).2 x.2.2⟩
      invFun := fun y ↦ ⟨(d : K)⁻¹ * y, by
        obtain ⟨⟨x, hx, hxy⟩, hy⟩ := y.2
        simp only at hxy
        have hx' : (d : K)⁻¹ * y = x := by rw [← hxy, inv_mul_cancel_left₀ hCastScaleNeZero]
        rw [hx']
        refine ⟨hx, (hcone x).1 ?_⟩
        rw [hxy]
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ hCastScaleNeZero _)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ hCastScaleNeZero _) }
  have hN : Algebra.norm ℚ (d : K) = (d : ℚ) ^ finrank ℚ K := by
    rw [← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  unfold fundamentalConeDirichletSum
  rw [← e.tsum_eq, ← tsum_mul_left]
  congr 1
  funext x
  have habs : ((|Algebra.norm ℚ ((d : K) * (x : K))| : ℝ) : ℂ) =
      (((d : ℝ) ^ finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) := by
    rw [map_mul, hN]
    push_cast [abs_mul, abs_pow]
    simp
  change W ((d : K) * (x : K)) * ((|Algebra.norm ℚ ((d : K) * (x : K))| : ℝ) : ℂ) ^ (-s) = _
  rw [habs, mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast
  ring

open Ideal in
private theorem isPrincipal_span_mul_iff β (hβ : β ≠ 0) (P : Ideal (𝓞 K)) :
    (span {β} * P).IsPrincipal ↔ P.IsPrincipal := by
  have hSideCondition : span {β} ≠ (⊥ : Ideal (𝓞 K)) := by
    rwa [Ne, span_singleton_eq_bot]
  constructor
  · intro h
    set y := Submodule.IsPrincipal.generator (span {β} * P) with hNormPowerDef
    have hy : span {y} = span {β} * P := span_singleton_generator _
    have hPrincipalGeneratorMem : y ∈ span {β} * P := Submodule.IsPrincipal.generator_mem _
    have hle : span {β} * P ≤ span {β} :=
      mul_le_inf.trans inf_le_left
    obtain ⟨a, ha⟩ := mem_span_singleton'.mp (hle hPrincipalGeneratorMem)
    have hP : P = span {a} := by
      apply mul_left_cancel₀ hSideCondition
      rw [← hy, ← ha, mul_comm a β, span_singleton_mul_span_singleton]
    rw [hP]
    exact ⟨⟨a, rfl⟩⟩
  · intro h
    have hP :=
      (span_singleton_generator P).symm
    rw [hP, span_singleton_mul_span_singleton]
    exact ⟨⟨_, rfl⟩⟩

open Algebra Submodule in
/-- Multiplying an ideal by a nonzero integral principal factor rescales its cone Dirichlet sum and pulls back its unit-invariant weight. -/
theorem cone_dirichlet_sum_span_mul (β : 𝓞 K) (hβ : β ≠ 0) (J : (Ideal (𝓞 K))⁰) (W : K → ℂ)
    (hW : ∀ (ε : (𝓞 K)ˣ) (x : K), W ((ε : 𝓞 K) * x) = W x) s :
    fundamentalConeDirichletSum (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) W s =
      ((|norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) *
        fundamentalConeDirichletSum (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ W ((β : K) * x)) s := by
  classical
  have hSideCondition : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set f : Ideal (𝓞 K) → ℂ := fun I ↦
    if h : I.IsPrincipal then W ((IsPrincipal.generator I : 𝓞 K) : K) else 0 with hPrincipalWeightDef
  have hf : ∀ a : 𝓞 K, a ≠ 0 → W (a : K) = f (Ideal.span {a}) := by
    intro a _
    have hp : (Ideal.span {a}).IsPrincipal := ⟨⟨a, rfl⟩⟩
    simp only [hPrincipalWeightDef, hp, ↓reduceDIte]
    have hg := IsPrincipal.span_singleton_generator (Ideal.span {a})
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hg)
    have hau : (a : K) = ((u : 𝓞 K) : K) *
        ((IsPrincipal.generator (Ideal.span {a}) : 𝓞 K) : K) := by
      have hu' := congrArg (fun x : 𝓞 K ↦ (x : K)) hu
      rw [← hu']; push_cast; ring
    rw [hau, hW]
  have hf' : ∀ a : 𝓞 K, a ≠ 0 →
      (fun x ↦ W ((β : K) * x)) (a : K) = (fun I ↦ f (Ideal.span {β} * I)) (Ideal.span {a}) := by
    intro a ha
    simp only
    rw [Ideal.span_singleton_mul_span_singleton, ← hf (β * a) (mul_ne_zero hβ ha)]
    push_cast; rfl
  have hJ' :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hSideCondition (nonZeroDivisors.coe_ne_zero J))
  have hL := cone_dirichlet_eq_principal_ideal_tsum ⟨_, hJ'⟩ W f hf s
  have hR := cone_dirichlet_eq_principal_ideal_tsum J (fun x ↦ W ((β : K) * x)) (fun I ↦ f (Ideal.span {β} * I)) hf' s
  change fundamentalConeDirichletSum (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) : Set K) W s = _ at hL
  rw [hL, hR]
  have hN : ((|norm ℚ (β : K)| : ℝ) : ℂ) = ((Ideal.absNorm (Ideal.span {β}) : ℕ) : ℂ) := by
    rw [Ideal.absNorm_span_singleton, ← coe_norm_int, ← ofReal_natCast,
      Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rfl
  let g : {P' : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P' ∧ (P' : Ideal (𝓞 K)).IsPrincipal} →
      {P : (Ideal (𝓞 K))⁰ // (Ideal.span {β} * (J : Ideal (𝓞 K))) ∣ P ∧
        (P : Ideal (𝓞 K)).IsPrincipal} := fun P' ↦
    ⟨⟨Ideal.span {β} * P', mem_nonZeroDivisors_of_ne_zero
      (mul_ne_zero hSideCondition (nonZeroDivisors.coe_ne_zero P'.1))⟩,
      mul_dvd_mul_left _ P'.2.1, (isPrincipal_span_mul_iff β hβ _).mpr P'.2.2⟩
  have hinj : Function.Injective g := by
    intro x y h
    have h1 := congrArg (fun z ↦ ((z.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) h
    simp only [g] at h1
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hSideCondition h1))
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨P, hP0⟩, ⟨Q, hQ⟩, hPp⟩
    have hQ' : P = Ideal.span {β} * ((J : Ideal (𝓞 K)) * Q) := by
      rw [← mul_assoc]; exact hQ
    have hIdealProductCondition : (J : Ideal (𝓞 K)) * Q ∈ (Ideal (𝓞 K))⁰ := by
      refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hP0 ?_
      rw [hQ', h0, mul_zero]
    refine ⟨⟨⟨_, hIdealProductCondition⟩, dvd_mul_right _ _, (isPrincipal_span_mul_iff β hβ _).mp ?_⟩, ?_⟩
    · rw [← hQ']; exact hPp
    · exact Subtype.ext (Subtype.ext hQ'.symm)
  let e := Equiv.ofBijective g ⟨hinj, hsurj⟩
  rw [← e.tsum_eq, hN, mul_left_comm,
    ← tsum_mul_left (a := ((Ideal.absNorm (Ideal.span {β}) : ℕ) : ℂ) ^ (-s))]
  congr 2
  funext P'
  change f (Ideal.span {β} * ((P'.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) *
      ((Ideal.absNorm (Ideal.span {β} * ((P'.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) : ℕ) : ℂ) ^ (-s) = _
  rw [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring

open FractionalIdeal Module in
/-- A nonzero field scalar multiplies the unweighted cone Dirichlet series of an ideal by the scalar's inverse absolute norm power. -/
theorem cone_dirichlet_sum_fractional_scale (α : K) (hα : α ≠ 0) (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    fundamentalConeDirichletSum ((spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
        (fun _ ↦ 1) s =
      ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) *
        fundamentalConeDirichletSum (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) (fun _ ↦ 1) s := by
  classical
  have hIntegralMultipleExists :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ α)
  obtain ⟨d, β, hd, hClearingRelation⟩ := hIntegralMultipleExists.exists_nsmul_eq (𝓞 K)
  have hClearedDenominatorEq : (β : K) = (d : K) * α := by
    rw [← nsmul_eq_mul, hClearingRelation]
  have hβ : β ≠ 0 := by
    intro h
    have : (β : K) = 0 := by rw [h]; rfl
    rw [hClearedDenominatorEq] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hd (by exact_mod_cast h1)
    · exact hα h1
  have hScaledSetEquality : (fun x ↦ (d : K) * x) ''
      ((spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
    rw [coeIdeal_mul, coeIdeal_span_singleton]
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, rfl⟩ := mem_singleton_mul.mp hz
      refine mem_singleton_mul.mpr ⟨j, hj, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [hClearedDenominatorEq]; ring
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_singleton_mul.mp hx
      refine ⟨α * j, mem_singleton_mul.mpr ⟨j, hj, rfl⟩, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [hClearedDenominatorEq]; ring
  have h1 := cone_dirichlet_sum_nat_mul_image
    ((spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
    (fun _ ↦ (1 : ℂ)) hd s
  have h2 := cone_dirichlet_sum_span_mul β hβ J (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ rfl) s
  rw [hScaledSetEquality, h2] at h1
  have hnorm : Algebra.norm ℚ (β : K) = (d : ℚ) ^ finrank ℚ K * Algebra.norm ℚ α := by
    rw [hClearedDenominatorEq, map_mul]
    congr 1
    rw [show (d : K) = algebraMap ℚ K (d : ℚ) by simp, Algebra.norm_algebraMap]
  have hcp : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) =
      ((d : ℂ) ^ finrank ℚ K) ^ (-s) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) := by
    have e : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) =
        (((d : ℝ) ^ finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) := by
      rw [hnorm]
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ finrank ℚ K)]
      push_cast
      ring
    rw [e, mul_cpow_ofReal_nonneg (by positivity) (abs_nonneg _)]
    push_cast
    rfl
  rw [hcp, mul_assoc] at h1
  have hSideCondition : ((d : ℂ) ^ finrank ℚ K) ^ (-s) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    intro h
    exact hd (by exact_mod_cast pow_eq_zero_iff'.mp h.1 |>.1)
  exact (mul_left_cancel₀ hSideCondition h1).symm

open ClassGroup in
/-- Taking trace duals permutes the ideal classes of chosen representatives up to nonzero principal fractional factors. -/
theorem exists_perm_dual_class_representatives {ι} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (shift_scale_tendsto_atTop : Function.Bijective fun i ↦ mk0 (J i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, ∃ α : K, α ≠ 0 ∧
      FractionalIdeal.dual ℤ ℚ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
          ((J (σ i) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  let e : ι ≃ ClassGroup (𝓞 K) := Equiv.ofBijective _ shift_scale_tendsto_atTop
  have hd : ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → FractionalIdeal.dual ℤ ℚ I ≠ 0 :=
    fun I hI ↦ FractionalIdeal.dual_ne_zero ℤ ℚ hI
  let d : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (hd 1 one_ne_zero)
  let f : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    (Equiv.inv _).trans (Equiv.mulLeft (mk K d))
  refine ⟨(e.trans f).trans e.symm, fun i ↦ ?_⟩
  set j := ((e.trans f).trans e.symm) i with hj
  have hDualClassEq : mk0 (J j) = mk K d * (mk0 (J i))⁻¹ := by
    have h : e j = f (e i) := by
      simp only [hj, Equiv.trans_apply, Equiv.apply_symm_apply]
    simpa only [e, f, Equiv.ofBijective_apply, Equiv.trans_apply, Equiv.inv_apply,
      Equiv.coe_mulLeft] using h
  have hJi :=
    (FractionalIdeal.mk0 K (J i)).ne_zero
  let u : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (hd _ hJi)
  have hu : u = d * (FractionalIdeal.mk0 K (J i))⁻¹ := by
    apply Units.ext
    simp only [u, d, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val,
      FractionalIdeal.coe_mk0]
    exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (L := K) (B := 𝓞 K) _
  have hClassOrNormalizationEq : mk K (u * (FractionalIdeal.mk0 K (J j))⁻¹) = 1 := by
    rw [map_mul, map_inv, mk_mk0, hDualClassEq, hu, map_mul, map_inv, mk_mk0,
      mul_inv_cancel]
  obtain ⟨α, hα⟩ := (FractionalIdeal.isPrincipal_iff _).1 (mk_eq_one_iff.1 hClassOrNormalizationEq)
  refine ⟨α, ?_, ?_⟩
  · rintro rfl
    rw [FractionalIdeal.spanSingleton_zero] at hα
    exact Units.ne_zero _ hα
  · calc FractionalIdeal.dual ℤ ℚ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          = (u : FractionalIdeal (𝓞 K)⁰ K) := rfl
      _ = ((u * (FractionalIdeal.mk0 K (J j))⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) * (FractionalIdeal.mk0 K (J j) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [← Units.val_mul, inv_mul_cancel_right]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
            ((J j : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [hα, FractionalIdeal.coe_mk0]

private lemma cone_dirichlet_sum_congr_weight S (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    s : fundamentalConeDirichletSum S W s = fundamentalConeDirichletSum S W' s := by
  unfold fundamentalConeDirichletSum
  congr 1
  funext x
  rw [h x x.2.1]

open ClassGroup Ideal Fintype in
/-- The Dedekind zeta function decomposes into cone series for class representatives whose trace-dual series match permuted representatives up to explicit norm powers. -/
theorem exists_zeta_cone_series_dual_perm (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          fundamentalConeDirichletSum (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → fundamentalConeDirichletSum (traceDualSet (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          fundamentalConeDirichletSum (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, mk0 I = C :=
    fun C ↦ mk0_surjective C
  choose R hR using hsurj
  set e := equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with hClassRepresentativesDef
  have hClassRepBijective : Function.Bijective fun i ↦ mk0 (J i) := by
    have : (fun i ↦ mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have hRepresentativeNormNonzero := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN := fun i h ↦
    hRepresentativeNormNonzero i (absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := exists_perm_dual_class_representatives J hClassRepBijective
  refine ⟨card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (hRepresentativeNormNonzero i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (HeckeRayCharacter.trivialObject K).modulus := fun i ↦ by
      have h1 : (HeckeRayCharacter.trivialObject K).modulus = ⊤ := rfl
      rw [h1, ← one_eq_top]
      exact isCoprime_one_right
    rw [← HeckeRayCharacter.trivial_hecke_lfunction_eq_dedekind_zeta (K := K) s, hecke_lfunction_eq_sum_cone_series (HeckeRayCharacter.trivialObject K) J hClassRepBijective hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine cone_dirichlet_sum_congr_weight _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, normalized_hecke_weight_apply_coe]
    show heckeIntegerWeight (HeckeRayCharacter.trivialObject K) a / 1 * realPlaceSignProduct ∅ (a : K) = 1
    rw [real_place_sign_product_empty, div_one, mul_one, heckeIntegerWeight]
    by_cases ha : a = 0
    · simp [ha, HeckeRayCharacter.trivialObject]
    · simp [ha, HeckeRayCharacter.trivialObject, real_place_sign_product_empty]
  · intro i s hs
    obtain ⟨α, hα, hDualRepresentativeFormula⟩ := hσ i
    have hSideCondition : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (hRepresentativeNormNonzero i)
    have habs := absNorm_fractional_dual_eq_inv _ hSideCondition
    rw [hDualRepresentativeFormula, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [trace_dual_set_eq_fractional_dual _ hSideCondition, hDualRepresentativeFormula, cone_dirichlet_sum_fractional_scale α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have hNormOrOrbitWitness : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← hNormOrOrbitWitness, ← ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, inv_cpow, cpow_neg, inv_inv]
    have hScalarSignOrAnnihilation : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg hScalarSignOrAnnihilation]
    exact Real.pi_pos.ne

end DedekindZetaFunctionalEquation2

namespace DedekindZetaFunctionalEquation2

open NumberField NumberField.InfinitePlace Complex

/-- Entire functions that agree to the right of one agree on the whole complex plane. -/
theorem entire_eq_of_eq_on_re_gt_one {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have hAnalyticOrUpperBound := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hga := hg.differentiableOn.analyticOnNhd isOpen_univ
  refine AnalyticOnNhd.eq_of_eventuallyEq hAnalyticOrUpperBound hga (z₀ := (2 : ℂ)) ?_
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  filter_upwards [hU.mem_nhds h2] with s hs using h s hs




variable {K} [Field K] [NumberField K]

/-- Simplifies the complex-power discriminant and norm prefactors appearing in the Dedekind zeta functional equation. -/
private lemma cpow_functional_eq_factor_simplify (a D c : ℝ) (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (s : ℂ) :
    (D : ℂ) ^ ((1 - s) / 2) * (a : ℂ) ^ (1 - s) * (1 / ((a : ℂ) * ((Real.sqrt D : ℝ) : ℂ))) *
      ((a * D * c : ℝ) : ℂ) ^ s = (D : ℂ) ^ (s / 2) * (c : ℂ) ^ s := by
  have e : ∀ x : ℝ, 0 < x → ∀ y : ℂ, (x : ℂ) ^ y = exp ((Real.log x : ℂ) * y) := fun x hx y ↦ by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]
  have hExpLogEquality : (a : ℂ) = exp (Real.log a : ℂ) := by
    rw [← ofReal_exp, Real.exp_log ha]
  have hSqrtExpFormula : ((Real.sqrt D : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD, ofReal_exp]
    push_cast
    ring_nf
  have hLogTripleProduct : Real.log (a * D * c) = Real.log a + Real.log D + Real.log c := by
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hD.ne']
  rw [e (a * D * c) (by positivity), hLogTripleProduct, e D hD, e D hD, e c hc, e a ha, hSqrtExpFormula, hExpLogEquality]
  simp only [one_div, ← exp_neg, ← exp_add]
  congr 1
  push_cast
  ring

/-- Shows that the dual-lattice character sum with trivial weight equals 1 whenever Tr(a * b) ∈ ℤ for all a ∈ L. -/
private lemma dual_lattice_sum_one_eq_one (L : AddSubgroup K) b
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    dualLatticeCharacterSum L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold dualLatticeCharacterSum
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  have : exp (2 * Real.pi * I * (((z : ℚ) : ℂ))) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I z]
    congr 1
    push_cast
    ring
  rw [this]
  simp

open FractionalIdeal Finset in
/-- Proves that the completed Dedekind zeta function of any number field K extends to an entire function satisfying ξ (1 - s) = ξ s. -/
theorem exists_completed_dedekindZeta_entire (K : Type) [Field K] [NumberField K] : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s := by
  classical
  obtain ⟨n, J, σ, shift_scale_tendsto_atTop, hζ, hDualRepresentativeFormula⟩ := exists_zeta_cone_series_dual_perm K
  obtain ⟨ρ, ρ', hP⟩ := exists_completed_cone_series_pair K
  have key := fun i ↦ hP (J i) (J i) ∅ (fun _ ↦ (1 : ℂ)) 1 (shift_scale_tendsto_atTop i) (shift_scale_tendsto_atTop i) le_rfl (by simp)
    (by simp) (by simp [realPlaceSignProduct])
  choose E Ê hE hDualEntire hPrimalCompletionAgreement hDualCompletionAgreement hFunctionalEquationData using key
  clear hP
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hPositiveNormOrScale : ∀ i, 0 < ((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    intro i
    have h0 := absNorm_nonneg (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have h1 : absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [Ne, absNorm_eq_zero_iff]
      exact shift_scale_tendsto_atTop i
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have hRepresentativeFamilyCondition : ∀ i, ((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ≠ 0 := by
    intro i
    rw [← ofReal_ratCast]
    exact_mod_cast (hPositiveNormOrScale i).ne'
  have hComplexAbsDiscrNeZero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hPrimalConeCompletionEq : ∀ i s, 1 < s.re → E i s = s * (s - 1) * parityGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      fundamentalConeDirichletSum (J i : Set K) (fun _ ↦ 1) s := by
    intro i s hs
    rw [hPrimalCompletionAgreement i s hs]
    simp only [realPlaceSignProduct, prod_empty, mul_one]
  have hDualConeCompletionEq : ∀ i s, 1 < s.re → Ê i s = s * (s - 1) * parityGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      fundamentalConeDirichletSum (traceDualSet (J i : Set K)) (fun _ ↦ 1) s := by
    intro i s hs
    rw [hDualCompletionAgreement i s hs]
    congr 1
    unfold fundamentalConeDirichletSum
    refine tsum_congr fun x ↦ ?_
    congr 1
    simp only [realPlaceSignProduct, prod_empty, mul_one]
    exact dual_lattice_sum_one_eq_one _ _ x.2.1
  have hrel : ∀ i s, E i s = 1 / (((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê i (1 - s) := by
    intro i s
    obtain ⟨u, -, hu1, hus⟩ := (hFunctionalEquationData i).1
    rw [hus s, hu1 rfl]
  have hβ : ∀ i, (((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
      |(discr K : ℚ)| * absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ)) =
      ((((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
        ((absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [← ofReal_ratCast]
    congr 1
    push_cast
    ring
  have hDualCompletionEq : ∀ i s, Ê i s = (((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      |(discr K : ℝ)| * ((absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) ^ s *
      E (σ i) s := by
    intro i s
    have hSideCondition : ((((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
        |(discr K : ℝ)| * ((absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :
        ℝ) : ℂ) ≠ 0 := by
      have := mul_pos (mul_pos (hPositiveNormOrScale i) hD) (hPositiveNormOrScale (σ i))
      exact_mod_cast this.ne'
    have h := entire_eq_of_eq_on_re_gt_one (hDualEntire i)
      ((differentiable_id.const_cpow (Or.inl hSideCondition)).mul (hE (σ i))) (fun s hs ↦ by
        dsimp only [Pi.mul_apply, id_eq]
        rw [hDualConeCompletionEq i s hs, hDualRepresentativeFormula i s hs, hPrimalConeCompletionEq (σ i) s hs, hβ i]
        ring)
    exact congrFun h s
  refine ⟨fun s ↦ ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ∑ i, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    ((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s, ?_, ?_, ?_⟩
  · refine Differentiable.const_mul (Differentiable.fun_sum fun i _ ↦ ?_) _
    exact (((differentiable_id.div_const 2).const_cpow (Or.inl hComplexAbsDiscrNeZero)).mul
      (differentiable_id.const_cpow (Or.inl (hRepresentativeFamilyCondition i)))).mul (hE i)
  · intro s
    simp only
    congr 1
    rw [← Equiv.sum_comp σ (fun i ↦ ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      ((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hrel i (1 - s), sub_sub_cancel, hDualCompletionEq i s]
    have hc := cpow_functional_eq_factor_simplify _ _ _ (hPositiveNormOrScale i) hD (hPositiveNormOrScale (σ i)) s
    rw [ofReal_ratCast, ofReal_ratCast] at hc
    calc _ = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ (1 - s) *
          (1 / (((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          ((((absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
            ((absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          E (σ i) s := by ring
      _ = _ := by rw [hc]
  · intro s hs
    simp only
    have hg : parityGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s =
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
      simp [parityGammaFactor]
    rw [hζ s hs]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hPrimalConeCompletionEq i s hs, hg]
    ring

end DedekindZetaFunctionalEquation2

theorem dedekind_zeta_functional_eq : DedekindZetaFunctionalEquation := fun K _ _ ↦ DedekindZetaFunctionalEquation2.exists_completed_dedekindZeta_entire K

namespace GaloisHeckeTheory

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]












variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]





end

namespace RelativeGaloisCharacters

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]





variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (E : IntermediateField K L) [IsGalois K E]




end

end RelativeGaloisCharacters

end GaloisHeckeTheory

namespace PrimeDecomposition

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]






end

end PrimeDecomposition
namespace GaloisHeckeTheory

namespace RelativeGaloisCharacters

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]



end

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]


variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]


variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


end

end RelativeGaloisCharacters

namespace RayClassLSeries

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}











open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))




variable {K M m}








end RayClassLSeries

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]











end

namespace RayClassLSeries

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))



open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}






end RayClassLSeries

namespace ScalarExtension

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]











end

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]




open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]






open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]








end ScalarExtension

end GaloisHeckeTheory

namespace PrimeDecomposition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]






end

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]




end

end PrimeDecomposition
namespace GaloisHeckeTheory

namespace ScalarExtension

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


namespace ScalarExtensionAction

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]





end






open scoped ComplexOrder

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]



open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]










open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]



















open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]







open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain









open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]










end ScalarExtensionAction

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


namespace PrimeLocalData

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum









open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]








open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))





open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}










namespace ExactLocalScalarExtension

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


open NumberField

open IsDedekindDomain FractionalIdeal











variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]











end ExactLocalScalarExtension

open scoped TensorProduct

open NumberField NumberField.InfinitePlace


variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]



open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}














end PrimeLocalData

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]


open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]




end ScalarExtension

namespace RayClassLSeries

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

















end RayClassLSeries

end GaloisHeckeTheory

end HeckeAnalysis
namespace HeckeAnalysis.HeckeAnalyticTransfer

open NumberField

variable {K} [Field K] [NumberField K]



/-- Establishes the entire continuation and functional equation ξ(1 - s) = ξ(s) for the completed Dedekind zeta function of every number field. -/
theorem dedekind_zeta_functional_eq : ZetaAndArtin.DedekindZetaFunctionalEquation := HeckeAnalysis.dedekind_zeta_functional_eq



end HeckeAnalysis.HeckeAnalyticTransfer
end
