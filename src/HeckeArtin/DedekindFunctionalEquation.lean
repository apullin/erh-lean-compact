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

local notation "Frac" K => FractionalIdeal (𝓞 K)⁰ K
local notation "NonzeroIdeal" K => (Ideal (𝓞 K))⁰

private abbrev InverseClassIdeals (J : (Frac K)ˣ) :=
  {I : NonzeroIdeal K // ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹}

private noncomputable abbrev inverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  ((Ideal.absNorm I : ℂ) ^ s)⁻¹

open Ideal in
/-- Groups the ideal sum into the norm fibers in the definition of the zeta function. -/
private theorem hasSum_ideal_norm {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal K ↦ inverseNormPower s I.1)
      (dedekindZeta K s) := by
  let f := inverseNormPower (K := K) s
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  let Fiber (n : ℕ) := {I : Ideal (𝓞 K) // absNorm I = n}
  let (n : ℕ) : Finite (Fiber n) :=
    (finite_setOfPred_absNorm_eq n).to_subtype
  have hs0 := ne_zero_of_one_lt_re hs
  let c (n : ℕ) : ℂ := Nat.card (Fiber n)
  have hterm (n : ℕ) : LSeries.term c s n = c n * ((n : ℂ) ^ s)⁻¹ := by
    rw [LSeries.term_of_ne_zero' hs0, div_eq_mul_inv]
  have hfiber (n : ℕ) (I : Fiber n) : f I = ((n : ℂ) ^ s)⁻¹ := by
    change ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹ = _
    rw [I.2]
  have hsum : Summable f := by
    apply Summable.of_norm
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine (DedekindZetaComparison.lSeriesSummable_dedekind_coeff (K := K) hs).norm.congr fun n ↦ ?_
    change ‖LSeries.term c s n‖ = ∑' I : Fiber n, ‖f I‖
    simp_rw [hfiber n, tsum_const, nsmul_eq_mul, hterm, norm_mul, c, Complex.norm_natCast]
  have hζ : HasSum f (dedekindZeta K s) := by
    convert hsum.hasSum using 1
    rw [← (hsum.hasSum.tsum_fiberwise (absNorm : Ideal (𝓞 K) → ℕ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change LSeries.term c s n = ∑' I : Fiber n, f I
    simp_rw [hfiber n, tsum_const, nsmul_eq_mul, hterm, c]
  have h0 (I : Ideal (𝓞 K)) (h : I ∉ NonzeroIdeal K) : f I = 0 := by
    have hi : I = ⊥ := by simpa [mem_nonZeroDivisors_iff_ne_zero] using h
    simp [f, inverseNormPower, hi, zero_cpow hs0]
  exact (hasSum_subtype_iff_of_support_subset (Function.support_subset_iff'.2 h0)).2 hζ

open FractionalIdeal ClassGroup mixedEmbedding mixedEmbedding.fundamentalCone in
/-- Cone elements in a fractional ideal correspond to nonzero integral ideals in its inverse
class, with one choice of torsion unit for each element generating the same principal ideal. -/
private theorem cone_class_equiv (J : (Frac K)ˣ) :
    ∃ e : InverseClassIdeals J × Units.torsion K ≃
      {x : K // x ∈ ((J : Frac K) : Set K) ∧ mixedEmbedding K x ∈ fundamentalCone K},
      ∀ p, spanSingleton (𝓞 K)⁰ (e p : K) = (J : Frac K) * (FractionalIdeal.mk0 K p.1.1 : Frac K) := by
  classical
  let C := InverseClassIdeals J
  let A := {x : K // x ∈ ((J : Frac K) : Set K) ∧ mixedEmbedding K x ∈ fundamentalCone K}
  let P (I : C) : (Frac K)ˣ := J * FractionalIdeal.mk0 K I.1
  let span (x : K) := spanSingleton (𝓞 K)⁰ x
  have hsmul (u : (𝓞 K)ˣ) (x : K) :
      mixedEmbedding K (u • x) = u • mixedEmbedding K x := by
    rw [Units.smul_def, Algebra.smul_def, unitSMul_smul, map_mul]
  have hspan (u : (𝓞 K)ˣ) (x : K) : span (u • x) = span x :=
    ((spanSingleton_eq_spanSingleton).2 ⟨u, rfl⟩).symm
  have hclass (I : NonzeroIdeal K) :
      ClassGroup.mk0 I = (ClassGroup.mk K J)⁻¹ ↔
        ∃ x : K, ((J * FractionalIdeal.mk0 K I : (Frac K)ˣ) : Frac K) = span x := by
    rw [← FractionalIdeal.isPrincipal_iff, ← mk_eq_one_iff, map_mul, mk_mk0, mul_eq_one_iff_eq_inv']
  have hgen (I : C) : ∃ x : K, mixedEmbedding K x ∈ fundamentalCone K ∧ span x = (P I : Frac K) := by
    obtain ⟨x, hx⟩ := (hclass I.1).1 I.2
    have hx0 : x ≠ 0 := spanSingleton_ne_zero_iff.1 (hx ▸ (P I).ne_zero)
    obtain ⟨u, hu⟩ := exists_unit_smul_mem (x := mixedEmbedding K x) (by
      simpa [norm_eq_norm, Algebra.norm_eq_zero_iff] using hx0)
    exact ⟨u • x, by rwa [hsmul], (hspan u x).trans hx.symm⟩
  choose x hx hP using hgen
  have hne {a : K} (ha : mixedEmbedding K a ∈ fundamentalCone K) : a ≠ 0 := by
    intro h
    have := norm_pos_of_mem ha
    simp [h] at this
  let g (p : C × Units.torsion K) : A :=
    ⟨p.2.1 • x p.1, spanSingleton_le_iff_mem.1 (by
      change span (p.2.1 • x p.1) ≤ _
      rw [hspan, hP]
      exact mul_le_of_le_one_right' coeIdeal_le_one),
      by rw [hsmul]; exact torsion_smul_mem_of_mem (hx p.1) p.2.2⟩
  have hg (p : C × Units.torsion K) : span (g p) = (P p.1 : Frac K) :=
    (hspan _ _).trans (hP _)
  have hinj : Function.Injective g := by
    rintro ⟨I, u⟩ ⟨I', v⟩ h
    have hs := (hg (I, u)).symm.trans ((congrArg (fun a : A ↦ span a) h).trans (hg (I', v)))
    have hi : I = I' := by
      apply Subtype.ext
      apply Subtype.ext
      exact coeIdeal_injective (mul_left_cancel₀ J.ne_zero hs)
    subst I'
    have hval : (u.1 : 𝓞 K) = v.1 := by
      have hv : u.1 • x I = v.1 • x I := congrArg Subtype.val h
      simp only [Units.smul_def, Algebra.smul_def] at hv
      exact RingOfIntegers.coe_injective (mul_right_cancel₀ (hne (hx I)) hv)
    exact Prod.ext rfl (Subtype.ext (Units.ext hval))
  have hsurj : Function.Surjective g := by
    intro a
    have ha := hne a.2.2
    obtain ⟨I, hI⟩ := le_one_iff_exists_coeIdeal.1 (show span a * (↑J : Frac K)⁻¹ ≤ 1 by
      rw [← mul_inv_cancel₀ J.ne_zero]
      gcongr
      exact spanSingleton_le_iff_mem.2 a.2.1)
    have hJI : (J : Frac K) * (I : Frac K) = span a := by
      rw [hI, mul_comm, mul_assoc, inv_mul_cancel₀ J.ne_zero, mul_one]
    have hI0 : I ≠ 0 := by
      intro he
      exact spanSingleton_ne_zero_iff.2 ha (show span a = 0 by simp [← hJI, he])
    let I₀ : NonzeroIdeal K := ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI0⟩
    let i : C := ⟨I₀, (hclass I₀).2 ⟨a, hJI⟩⟩
    obtain ⟨u, hu⟩ := spanSingleton_eq_spanSingleton.1 ((hP i).trans hJI)
    have hut := (unit_smul_mem_iff_mem_torsion (hx i) u).1 (by rw [← hsmul, hu]; exact a.2.2)
    exact ⟨(i, ⟨u, hut⟩), Subtype.ext hu⟩
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hg⟩

private theorem fractional_absNorm_pos (J : (Frac K)ˣ) :
    0 < (FractionalIdeal.absNorm (J : Frac K) : ℝ) :=
  Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp J.ne_zero)))

open FractionalIdeal in
/-- Normalizing by the ideal norm leaves a sum depending only on its inverse ideal class. -/
private theorem normalized_cone_eq_class_sum (J : (Frac K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    (absNorm (J : Frac K) : ℂ) ^ s * fundamentalConeDirichletSum ((J : Frac K) : Set K) (fun _ ↦ 1) s =
      (Units.torsionOrder K : ℂ) * ∑' I : InverseClassIdeals J,
        inverseNormPower s I.1.1 := by
  obtain ⟨e, he⟩ := cone_class_equiv J
  unfold fundamentalConeDirichletSum
  rw [← e.tsum_eq, ← tsum_mul_left]
  let a : ℝ := absNorm (J : Frac K)
  have ha : 0 < a := fractional_absNorm_pos J
  let f (I : InverseClassIdeals J) := inverseNormPower s I.1.1
  have hf : Summable f := (hasSum_ideal_norm (K := K) hs).summable.subtype _
  have hp : Summable (fun p : _ × Units.torsion K ↦ f p.1) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa only [tsum_const, nsmul_eq_mul] using hf.norm.mul_left (Nat.card (Units.torsion K) : ℝ)
  have hprod : (∑' p : _ × Units.torsion K, f p.1) = (Units.torsionOrder K : ℂ) * ∑' I, f I := by
    rw [hp.tsum_prod]
    simp only [tsum_const, nsmul_eq_mul, tsum_mul_left, Units.torsionOrder]
  rw [← hprod]
  refine tsum_congr fun p ↦ ?_
  have hn := congrArg absNorm (he p)
  rw [absNorm_span_singleton, map_mul, coe_mk0, coeIdeal_absNorm] at hn
  rw [one_mul, ← Rat.cast_abs, hn, Rat.cast_mul, Rat.cast_natCast, ← ofReal_ratCast, ofReal_mul]
  have ha0 : (a : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 ha.ne'))
  rw [mul_cpow_ofReal_nonneg ha.le (Nat.cast_nonneg _), cpow_neg, cpow_neg,
    ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, ofReal_natCast]

open ClassGroup FractionalIdeal in
private theorem cone_family_eq_zeta {ι : Type*} [Fintype ι] (J : ι → (Frac K)ˣ)
    (hJ : Function.Bijective fun i ↦ ClassGroup.mk K (J i)) {s : ℂ} (hs : 1 < s.re) :
    ∑ i, (absNorm (J i : Frac K) : ℂ) ^ s * fundamentalConeDirichletSum ((J i : Frac K) : Set K) (fun _ ↦ 1) s =
      (Units.torsionOrder K : ℂ) * dedekindZeta K s := by
  classical
  let e := (Equiv.ofBijective _ hJ).trans (Equiv.inv _)
  have h := ((hasSum_ideal_norm (K := K) hs).tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [tsum_fintype] at h
  rw [← h, ← e.sum_comp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ normalized_cone_eq_class_sum (J i) hs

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
  simpa [mul_assoc, mul_left_comm, mul_comm] using exp_int_mul_two_pi_mul_I z

end DedekindZetaFunctionalEquation2
end HeckeAnalysis

namespace HeckeAnalysis.HeckeAnalyticTransfer

open DedekindZetaFunctionalEquation2 NumberField NumberField.InfinitePlace Complex ClassGroup FractionalIdeal Finset
open scoped nonZeroDivisors

local notation "Frac" K => FractionalIdeal (𝓞 K)⁰ K

/-- Establishes the entire continuation and functional equation ξ(1 - s) = ξ(s) for the completed Dedekind zeta function of every number field. -/
theorem dedekind_zeta_functional_eq : ZetaAndArtin.DedekindZetaFunctionalEquation := by
  intro K _ _
  classical
  choose R hR using (ClassGroup.mk0_surjective (R := 𝓞 K))
  let J (c : ClassGroup (𝓞 K)) := FractionalIdeal.mk0 K (R c)
  have hJ (c) : ClassGroup.mk K (J c) = c := (mk_mk0 K _).trans (hR c)
  let D := |(discr K : ℝ)|
  let d := Real.sqrt D
  have hD : 0 < D := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have hd : 0 < d := Real.sqrt_pos.2 hD
  have hdsq : d * d = D := Real.mul_self_sqrt hD.le
  let dualOne : (Frac K)ˣ := _root_.Units.mk0 (dual ℤ ℚ 1) (dual_ne_zero ℤ ℚ one_ne_zero)
  let Jdual (L : (Frac K)ˣ) := dualOne * L⁻¹
  have hdualIdeal (L : (Frac K)ˣ) : (Jdual L : Frac K) = dual ℤ ℚ (L : Frac K) := by
    simpa only [Jdual, dualOne, _root_.Units.val_mk0, _root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val]
      using (dual_eq_mul_inv ℤ ℚ (L : Frac K)).symm
  have hJbij : Function.Bijective fun c ↦ ClassGroup.mk K (J c) := by
    rw [show (fun c ↦ ClassGroup.mk K (J c)) = id from funext hJ]
    exact Function.bijective_id
  let e := (Equiv.inv _).trans (Equiv.mulLeft (ClassGroup.mk K dualOne))
  have hDbij : Function.Bijective fun c ↦ ClassGroup.mk K (Jdual (J c)) := by
    convert e.bijective using 1
    ext c
    change ClassGroup.mk K (dualOne * (J c)⁻¹) = _
    rw [map_mul, map_inv, hJ]
    rfl
  let a (L : (Frac K)ˣ) : ℝ := absNorm (L : Frac K)
  have ha (L : (Frac K)ˣ) : 0 < a L := fractional_absNorm_pos L
  have hdualNorm : a dualOne = D⁻¹ := by
    change ((absNorm (dual ℤ ℚ (1 : Frac K)) : ℚ) : ℝ) = _
    rw [← inv_inv (dual ℤ ℚ (1 : Frac K)),
      ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
      coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_inv, Rat.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hnorm (L : (Frac K)ˣ) : d * a (Jdual L) = (d * a L)⁻¹ := by
    change d * ((absNorm (↑(dualOne * L⁻¹) : Frac K) : ℚ) : ℝ) = _
    rw [_root_.Units.val_mul, _root_.Units.val_inv_eq_inv_val, map_mul, map_inv₀, Rat.cast_mul, Rat.cast_inv]
    change d * (a dualOne * (a L)⁻¹) = _
    rw [hdualNorm, ← hdsq]
    have := (ha L).ne'
    field_simp
  obtain ⟨_, _, hP⟩ := exists_completed_cone_series_pair K
  have hp (c) := hP (J c) (J c) ∅ (fun _ ↦ 1) 1 (J c).ne_zero (J c).ne_zero le_rfl
    (by simp) (by simp) (by simp [realPlaceSignProduct])
  choose E Ê hE hÊ hprimal hdual hfe using hp
  clear hP
  let G (s : ℂ) := s * (s - 1) * parityGammaFactor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s
  have hEeq (c) (s : ℂ) (hs : 1 < s.re) :
      E c s = G s * fundamentalConeDirichletSum ((J c : Frac K) : Set K) (fun _ ↦ 1) s := by
    simpa [G, realPlaceSignProduct] using hprimal c s hs
  have hÊeq (c) (s : ℂ) (hs : 1 < s.re) :
      Ê c s = G s * fundamentalConeDirichletSum ((Jdual (J c) : Frac K) : Set K) (fun _ ↦ 1) s := by
    rw [hdual c s hs]
    congr 1
    have hset : traceDualSet ((J c : Frac K) : Set K) = ((Jdual (J c) : Frac K) : Set K) := by
      ext x
      simp [hdualIdeal, traceDualSet, FractionalIdeal.mem_dual (J c).ne_zero, mul_comm x, eq_comm]
    unfold fundamentalConeDirichletSum
    rw [← hset]
    refine tsum_congr fun x ↦ ?_
    congr 1
    simp only [realPlaceSignProduct, prod_empty, mul_one]
    exact dual_lattice_sum_one_eq_one _ _ x.2.1
  let w : ℂ := Units.torsionOrder K
  let F (L : ClassGroup (𝓞 K) → (Frac K)ˣ) (B : ClassGroup (𝓞 K) → ℂ → ℂ) (s : ℂ) :=
    ∑ c, ((d * a (L c) : ℝ) : ℂ) ^ s * B c s
  have hdiff (L B) (hB : ∀ c, Differentiable ℂ (B c)) : Differentiable ℂ (F L B) :=
    Differentiable.fun_sum fun c _ ↦
      (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.2 (mul_pos hd (ha _)).ne'))).mul (hB c)
  have hagree (L B) (hL : Function.Bijective fun c ↦ ClassGroup.mk K (L c))
      (hB : ∀ c (s : ℂ), 1 < s.re →
        B c s = G s * fundamentalConeDirichletSum ((L c : Frac K) : Set K) (fun _ ↦ 1) s)
      (s : ℂ) (hs : 1 < s.re) :
      F L B s = (d : ℂ) ^ s * G s * (w * dedekindZeta K s) := by
    rw [show w * dedekindZeta K s = _ from (cone_family_eq_zeta L hL hs).symm, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hB c s hs, ofReal_mul, mul_cpow_ofReal_nonneg hd.le (ha _).le]
    simp only [a, ofReal_ratCast]
    ring
  have hEq : F J E = F (fun c ↦ Jdual (J c)) Ê := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ (hdiff J E hE).analyticAt z)
      (fun z _ ↦ (hdiff _ Ê hÊ).analyticAt z) (z₀ := (2 : ℂ)) ?_
    have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2] with s hs
    rw [hagree J E hJbij hEeq s hs, hagree _ Ê hDbij hÊeq s hs]
  have hrefl (s : ℂ) : F J E (1 - s) = F (fun c ↦ Jdual (J c)) Ê s := by
    refine sum_congr rfl fun c _ ↦ ?_
    obtain ⟨u, -, hu, h⟩ := (hfe c).1
    have hb : ((d * a (J c) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hd (ha _)).ne'
    have hbase : (absNorm (J c : Frac K) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) =
        ((d * a (J c) : ℝ) : ℂ) := by simp [ofReal_mul, a, d, D, mul_comm]
    rw [h (1 - s), hu rfl, sub_sub_cancel, hbase, hnorm, ofReal_inv,
      inv_cpow_ofReal_nonneg (mul_nonneg hd.le (ha _).le), cpow_sub _ _ hb, cpow_one]
    field_simp [hb]
  refine ⟨fun s ↦ w⁻¹ * F J E s, (hdiff J E hE).const_mul _, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · change w⁻¹ * F J E (1 - s) = w⁻¹ * F J E s
    rw [hrefl, ← hEq]
  · change w⁻¹ * F J E s = _
    rw [hagree J E hJbij hEeq s hs]
    have hw : w ≠ 0 := Nat.cast_ne_zero.2 (Units.torsionOrder_ne_zero K)
    have hdexp : (d : ℂ) ^ s = (D : ℂ) ^ (s / 2) := by
      rw [← hdsq, ofReal_mul, mul_cpow_ofReal_nonneg hd.le hd.le,
        ← cpow_add _ _ (ofReal_ne_zero.2 hd.ne')]
      congr 1
      ring
    rw [hdexp]
    dsimp [D, G]
    simp only [parityGammaFactor, card_empty, Nat.sub_zero, pow_zero, mul_one]
    field_simp [hw]

end HeckeAnalysis.HeckeAnalyticTransfer
end
