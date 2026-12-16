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
theorem exists_frobenius_invariant_shukta : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A ∧ Field.IsFrobeniusInvariant A :=
  nonempty_filtered_construction_model.some.toGaussianModel.nonempty_general_model_of_binary.some.nonempty_lifted_shukta_model.some.nonempty_shukta_construction_data.some.exists_exact_frobenius_shukta

end ShuktaAnalysis
end
namespace ShuktaAnalysis

open Real Filter NumberField HasShortIntervalPrimeSupport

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
  · have := (finite_primes_over_int_span (L := L) P).to_subtype
    rw [div_eq_one_iff_eq (by aesop), Nat.cast_inj] at h1
    obtain ⟨⟨Q, _, hF⟩, hQ⟩ := ((Subtype.impEmbedding _ _ fun Q h ↦ h.1).injective.bijective_of_nat_card_le
      h1.ge).2 ⟨𝔓, hPrimeSupportCondition⟩
    cases hQ
    exact ⟨(is_arith_frob_one_iff_abs_norm_eq hPp hPrimeSupportCondition).1 hF, hc.2⟩
  · simp_all

open RingHom Field Finset Ideal in
/-- Computes a Frobenius share by counting compatible residue homomorphisms and dividing by the field degree. -/
theorem frob_share_eq_card_homs_div_finrank {P : ℕ} [Fact P.Prime] (hd : ¬ (P : ℤ) ∣ discr L)
    (σ : L ≃ₐ[ℚ] L) :
    arithmeticFrobeniusShare L σ P =
      (Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P} : ℝ) /
        Module.finrank ℚ L := by
  have hP : P.Prime := Fact.out
  let T := {Q : Ideal (𝓞 L) // Q ∈ (span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ σ Q}
  let S := {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P}
  let g : S → T := fun ι ↦ ⟨ker ι.1, ⟨ker_isPrime _, (residue_kernel_maximal_lies_over P ι.1).2⟩,
    (residue_frob_iff_is_arith_frob P ι.1 σ).1 ι.2⟩
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) :=
    Nat.finite_of_card_ne_zero ((card_residue_homs_eq_finrank P hd).trans_ne Module.finrank_pos.ne')
  have := @Fintype.ofFinite T ((finite_primes_over_int_span (L := L) P).subset fun Q hQ ↦ hQ.1).to_subtype
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    refine sum_congr rfl fun Q _ ↦ ?_
    have := is_maximal_of_mem_primes_over_prime hP Q.2.1
    have := Q.2.1.2
    obtain ⟨ι₀, h₀⟩ := Field.exists_residue_hom_with_kernel P Q.1
      (by simpa using (mem_of_liesOver Q.1 (span {(P : ℤ)}) (P : ℤ)).1 (mem_span_singleton_self _))
    let e : {ι : S // g ι = Q} ≃ {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | ker ι = ker ι₀} :=
      { toFun ι := ⟨ι.1.1, by aesop⟩
        invFun ι := ⟨⟨ι.1, (residue_frob_iff_is_arith_frob P ι.1 σ).2 (by aesop)⟩, Subtype.ext (by aesop)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Nat.card_congr e, residue_homs_same_kernel_eq_frob_orbit,
      Nat.card_range_of_injective (iterate_frobenius_residue_injective P ι₀), Nat.card_fin, h₀]
  rw [arithmeticFrobeniusShare, if_pos ⟨hP, hd⟩, div_eq_div_iff (by exact_mod_cast card_primes_over_prime_ne_zero hP)
    (by exact_mod_cast Module.finrank_pos.ne')]
  exact_mod_cast (by
    rw [hS, sum_mul, sum_congr rfl fun Q _ ↦ (mul_comm _ _).trans (card_primes_mul_inertia_deg_eq_finrank hP hd Q.2.1)]
    simp
    exact .inl rfl : _ = _)

variable (L) in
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

variable (L) in
open Ideal Module Fintype in
/-- Eventually a short split prime cluster admits controlled generators and perturbations, with logarithmic mass bounded below by its relative width to dimension plus one. -/
theorem exists_short_split_prime_cluster {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          IsShortSplitPrimeCluster L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  open Finset Real in
  classical
  set d := finrank ℚ L
  have hd : 0 < d := finrank_pos
  obtain ⟨cg, gBound, hcg, hGBound, h⟩ := Field.exists_balanced_ideal_element_factor L
  have hgen : ∀ P ∈ completelySplitPrimeSet L, ∃ 𝔓 𝔪 z, 𝔓 ∈ (span {(P : ℤ)}).primesOver (𝓞 L) ∧ absNorm 𝔓 = P ∧
      span {(z : 𝓞 L)} = 𝔓 * 𝔪 ∧ (⌈gBound⌉₊.factorial : 𝓞 L) ∈ 𝔪 ∧ ∀ σ : L →+* ℂ,
        cg * (P : ℝ) ^ ((1 : ℝ) / d) ≤ ‖σ z‖ ∧ ‖σ z‖ ≤ gBound * (P : ℝ) ^ ((1 : ℝ) / d) := by
    intro P hP
    have := int_span_nat_prime_is_maximal hP.1
    obtain ⟨⟨𝔓, h𝔓⟩⟩ : Nonempty ((span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
    obtain ⟨z, -, -, hσ, 𝔪, h1, -, h2⟩ := h 𝔓 (ne_bot_of_mem_primes_over_prime hP.1 h𝔓)
    have hn := (abs_norm_eq_and_discr_of_split hP h𝔓).1
    exact ⟨𝔓, 𝔪, z, h𝔓, hn, h1, le_of_dvd h2 (mem_span_singleton_self _), hn ▸ hσ⟩
  set m₀ := Nat.factorial ⌈gBound⌉₊
  have hm : 0 < m₀ := by positivity
  choose! 𝔓 𝔪 z hgen using hgen
  have := @ofFinite _ (finiteQuotientOfFreeOfNeBot (span {(m₀ : 𝓞 L)}) (by simpa using hm.ne'))
  set K := card (𝓞 L ⧸ span {(m₀ : 𝓞 L)}) * (3 * (8 * gBound / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, hBc⟩ := exists_split_prime_dyadic_log_mass L hA
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C, 4 * K / c ≤ C ∧ cg⁻¹ ≤ C ∧ gBound ≤ C :=
    ⟨max (max (4 * K / c) cg⁻¹) gBound, by simp⟩
  refine ⟨B + 1, C, m₀, hGBound.trans_le hC3, hm, ?_⟩
  filter_upwards [hBc, eventually_log_le_short_window_mass hA (half_pos (div_pos hc hK0)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x ⟨Y₀, hY₀x, hY₀B, hsum⟩ hlog hx2 hxm ζ hζ hζ1
  have hx0 : 0 < x := by linarith
  have hζ0 := (rpow_pos_of_pos hx0 _).trans_le hζ
  have hY₀ := (rpow_pos_of_pos hx0 _).trans_le hY₀x
  set s := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2
  have hs0 : 0 < s := by positivity
  set N := ⌈gBound * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊
  set T := (Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ completelySplitPrimeSet L) with hT
  have hTm : ∀ P ∈ T, P ∈ completelySplitPrimeSet L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, mem_filter, mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key := fun P : ℕ ↦ (Ideal.Quotient.mk (span {(m₀ : 𝓞 L)}) (z P), infinitePlaceCell s (z P : L),
    ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with hkey
  have hmaps : ∀ P ∈ T, key P ∈ univ ×ˢ (infinitePlaceGrid N ×ˢ range (⌊2 / ζ⌋₊ + 1)) := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    simp only [hkey, mem_product, mem_univ, true_and, mem_range, Nat.lt_succ_iff]
    refine ⟨infinite_place_cell_mem_grid hs0 ((house_le_iff_all_embedding_norms (by positivity)).2
      fun σ ↦ ((hgen P hPs).2.2.2.2 σ).2.trans (by gcongr)), Nat.floor_le_floor ?_⟩
    rw [div_le_div_iff₀ (by positivity) hζ0]
    nlinarith
  set b := c * Y₀ * ζ ^ (d + 1) / K with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨y, -, hy⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ (nonempty_of_sum_ne_zero ((mul_pos hc hY₀).trans_le hsum).ne').choose_spec⟩
    (b := b) (by
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ K / ζ ^ (d + 1)) hb0.le).trans (le_of_eq_of_le ?_ hsum)
      · rw [card_product, card_product, card_univ, card_infinite_place_grid_le,
          Finset.card_range, Nat.cast_mul, hK, mul_div_assoc]
        gcongr
        exact short_interval_box_count_le hd hm hGBound.le hζ0 hζ1 hY₀
      rw [hb]
      field_simp)
  set F := T.filter (key · = y)
  have hFne := nonempty_of_sum_ne_zero (hb0.trans_le hy).ne'
  set Y := F.min' hFne
  have hYF := F.min'_mem hFne
  obtain ⟨hYT, hYy⟩ := mem_filter.1 hYF
  obtain ⟨hYs, hY₀Y, hY2⟩ := hTm Y hYT
  obtain ⟨h𝔓Y, hnY, hspanY, hmemY, hσY⟩ := hgen Y hYs
  have hYx := hY₀x.trans hY₀Y
  have hmY : m₀ < Y := by exact_mod_cast hxm.trans_le hYx
  refine ⟨Y, F.erase Y, 𝔓 Y, z Y, 𝔓, hYx, ?_, hmY, ⟨h𝔓Y.1, hnY, hYs,
    fun x hx ↦ mem_span_singleton.1 (hspanY ▸ mul_mem_mul_rev hx hmemY),
    fun φ ↦ ⟨((le_div_iff₀' hcg).2 (hσY φ).1).trans (by rw [div_eq_inv_mul]; gcongr), (hσY φ).2.trans (by gcongr)⟩,
    fun P hP ↦ ?_⟩, ?_⟩
  · rw [rpow_add_one hx0.ne']
    nlinarith [rpow_nonneg hx0.le B]
  · obtain ⟨hne, hPF⟩ := mem_erase.1 hP
    obtain ⟨hPT, hPy⟩ := mem_filter.1 hPF
    have hPs := (hTm P hPT).1
    obtain ⟨h𝔓P, hnP, hspanP, hmemP, -⟩ := hgen P hPs
    have hYP : Y < P := lt_of_le_of_ne (F.min'_le P hPF) hne.symm
    have hm𝔓 : (m₀ : 𝓞 L) ∉ 𝔓 P := fun h ↦ by
      have := h𝔓P.2
      have := Int.le_of_dvd (by omega)
        (mem_span_singleton.1 ((mem_of_liesOver (𝔓 P) (span {(P : ℤ)}) (m₀ : ℤ)).2 (by simpa)))
      omega
    have hk := hPy.trans hYy.symm
    simp only [hkey, Prod.mk.injEq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    refine ⟨hPs, hYP, ?_, h𝔓P, ?_, ?_⟩
    · have := h3 ▸ Nat.lt_floor_add_one ((P : ℝ) / (ζ * Y₀))
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Y / (ζ * Y₀))
      have : (P : ℝ) - Y < ζ * Y₀ := by rw [← div_lt_one (by positivity), sub_div]; linarith
      nlinarith
    · rw [← span_singleton_le_iff_mem, hspanY, h𝔓P.1.mul_le]
      rintro (h | h)
      · exact hne (by rw [← hnP, ← hnY, (is_maximal_of_mem_primes_over_prime hYs.1 h𝔓Y).eq_of_le h𝔓P.1.ne_top h])
      · exact hm𝔓 (h hmemY)
    · obtain ⟨w, hw⟩ := mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
      have h4 := house_sub_le_of_same_arch_cell hs0 h2
      norm_cast at h4
      rw [hw, house_le_iff_all_embedding_norms (by positivity)] at h4
      replace hw := eq_add_of_sub_eq' hw
      refine ⟨w, (house_le_iff_all_embedding_norms (by positivity)).2 fun φ ↦ ?_, ?_, ?_⟩
      · have := h4 φ
        push_cast at this
        simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at this
        exact (le_of_mul_le_mul_left (this.trans_eq (by ring : 2 * s = m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d))))
          (by positivity)).trans (by gcongr)
      · rw [← hw, ← span_singleton_le_iff_mem, hspanP]
        exact mul_le_left
      · rw [← hw, ← span_singleton_le_iff_mem, hspanP, ← dvd_iff_le, pow_two,
          mul_dvd_mul_iff_left (ne_bot_of_mem_primes_over_prime hPs.1 h𝔓P), dvd_iff_le]
        exact fun h ↦ hm𝔓 (h hmemP)
  · have hmid : c / K / 2 * Y₀ * ζ ^ (d + 1) = b / 2 := by ring
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 :=
      calc _ ≤ ζ ^ (d + 1) * (2 * Y₀) / (4 * K / c) := by gcongr
        _ = b / 2 := by
          rw [hb]
          field_simp
          ring
    linarith [sum_erase_add _ (fun P : ℕ ↦ log P) hYF,
      log_le_log (hY₀.trans_le hY₀Y) hY2, hlog Y₀ ζ hY₀x hζ]

end ShuktaAnalysis
end
end
