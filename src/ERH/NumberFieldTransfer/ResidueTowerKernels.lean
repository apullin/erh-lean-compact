module

public import ERH.NumberFieldTransfer.RandomizedRadixLifts

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' componentModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero componentModulus] [NeZero q]

open ZMod in
/-- Equality of both upper digit blocks is equivalent to equality of the full upper component of the outer digits. -/
private theorem split_high_eq_iff_outer_fst_eq (x y : modularBasisCoordinates D (m0 * M * v₁ * v'))
    (h : (outerDigits m0 M (v₁ * v') x).2 = (outerDigits m0 M (v₁ * v') y).2) :
    let p := truncatedOuterDigits m0 M v₁ (m0 * M * v₁)
    let t := tailDigits (m0 * M * v₁) v'
    ((p x).1 = (p y).1 ∧ t x = t y) ↔ (outerDigits m0 M (v₁ * v') x).1 = (outerDigits m0 M (v₁ * v') y).1 := by
  have e := congrArg (fun s : Setoid _ ↦ s.r x y)
    (ker_outer_digits_eq_ker_split_outer (m0 := m0) (M := M) (v₁ := v₁) (v' := v') (componentModulus := m0 * M * v₁) rfl rfl)
  simp only [Setoid.ker_def, Prod.ext_iff, truncatedOuterDigits, outerDigits] at e h ⊢
  simpa only [h, and_true] using (Iff.of_eq e).symm

open ZMod in
private theorem quotient_eq_iff_outer_fst_eq {v : ℕ} (hq : q = m0 * M * v) (x y : modularBasisCoordinates D q) :
    optionalClassCode (m0 * M) x = optionalClassCode (m0 * M) y ↔ (outerDigits m0 M v x).1 = (outerDigits m0 M v y).1 := by
  subst q
  simp only [funext_iff, optionalClassCode, outerDigits, natCast_eq_natCast_iff']
  exact forall_congr' fun j ↦ by
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (val_lt (x j))),
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (val_lt (y j)))]

private theorem uniform_reduce_of_eq {A : Type} [CommRing A] (b : Module.Basis D ℤ A)
    {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : DigitSampleSpace → A}
    (hu : IsLocallyUniform (fun o ↦ reduceBasisCoords b q (V o))) :
    IsLocallyUniform (fun o ↦ reduceBasisCoords b q' (V o)) := by
  subst q'
  exact hu

private theorem reduce_eq_iff_sub_mem {A : Type} [CommRing A] (b : Module.Basis D ℤ A) q {x y : A} :
    reduceBasisCoords b q x = reduceBasisCoords b q y ↔ x - y ∈ Ideal.span {(q : A)} := by
  simpa only [← reduce_basis_coords_hom_apply, map_sub, sub_eq_zero] using reduce_basis_coords_eq_zero_iff b q (x - y)

private theorem cast_val_eq_of_lift_sub_mem_span c {q : ℕ} (z w : modularBasisCoordinates D q)
    (h : liftModularBasisVector c z - liftModularBasisVector c w ∈ Ideal.span {(m0 : O)}) j :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  simpa [reduceBasisCoords, basis_repr_lift_modular_vector] using congrFun ((reduce_eq_iff_sub_mem c m0).2 h) j

private theorem mul_mem_ideal_mul_span_iff {I} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  simpa [mul_comm _ c, hc]

open Ideal in
private theorem nat_mul_mem_span_mul_iff [CharZero O] {N₀} t :
    (m0 : O) * t ∈ span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ span {(N₀ : O)} := by
  rw [mem_span_singleton, mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

open Ideal in
private theorem span_nat_mul_le_span_left {N₀} :
    span {((m0 * N₀ : ℕ) : O)} ≤ span {(m0 : O)} :=
  span_singleton_le_span_singleton.2 ⟨N₀, by simp⟩

/-- The prefix lift modulo an ideal together with its upper quotient coordinates and the discarded tail digits. -/
def prefixQuotientProbe (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M componentModulus v' : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (lowerFrameTruncation componentModulus x)), optionalClassCode (m0 * M) (lowerFrameTruncation componentModulus x), tailDigits componentModulus v' x)

/-- The full basis lift modulo an ideal paired with the quotient coordinates above the middle block. -/
def fullQuotientProbe (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b' x), optionalClassCode (m0 * M) x)

open Setoid in
private theorem ker_eq_aux {A H L F M : Prop} (h₀ : A → L) (h₁ : L → (H ↔ M)) (h₂ : M ∧ L → (A ↔ F)) :
    (A ∧ H) ↔ F ∧ M ∧ L := by
  grind

private theorem ker_prefix_aux {δ} {𝔫 : Ideal O} b (h𝔫 : 𝔫 ≤ Ideal.span {(m0 : O)}) (f : modularBasisCoordinates D (m0 * M * v₁ * v') → δ)
    (key : ∀ x y, (m0 : O) * (liftModularBasisVector b (middleDigits m0 M x) - liftModularBasisVector b (middleDigits m0 M y)) ∈ 𝔫 ↔ f x = f y) :
    Setoid.ker (prefixQuotientProbe b 𝔫 m0 M (m0 * M * v₁) v') = Setoid.ker fun x ↦ (f x, outerDigits m0 M (v₁ * v') x) := by
  ext x y
  simp only [Setoid.ker_def, Prod.ext_iff]
  refine ker_eq_aux (fun hc ↦ funext fun j ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
  · have e := cast_val_eq_of_lift_sub_mem_span b _ _ (h𝔫 (Ideal.Quotient.eq.1 hc)) j
    simpa only [outerDigits, lowerFrameTruncation, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
      Nat.mod_mod_of_dvd _ ((dvd_mul_right m0 M).trans (dvd_mul_right (m0 * M) v₁))] using e
  · simp only [prefixQuotientProbe, quotient_eq_iff_outer_fst_eq (v := v₁) rfl]
    exact split_high_eq_iff_outer_fst_eq x y h
  · dsimp only [prefixQuotientProbe]
    rw [Ideal.Quotient.eq, lift_prefix_eq_middle_add_cut_shift rfl rfl b x, lift_prefix_eq_middle_add_cut_shift rfl rfl b y,
      Prod.ext h.1 h.2, add_sub_add_right_eq_sub, ← mul_sub, key]

private theorem ker_full_aux {δ} {𝔫 : Ideal O} b b' (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (h𝔫 : 𝔫 ≤ Ideal.span {(m0 : O)})
    (f : modularBasisCoordinates D (m0 * M * v₁ * v') → δ)
    (key : ∀ x y, σ ((m0 : O) * (liftModularBasisVector b (middleDigits m0 M x) - liftModularBasisVector b (middleDigits m0 M y))) ∈ 𝔫 ↔ f x = f y) :
    Setoid.ker (fullQuotientProbe b' 𝔫 m0 M) = Setoid.ker fun x ↦ (f x, outerDigits m0 M (v₁ * v') x) := by
  ext x y
  simp only [Setoid.ker_def, Prod.ext_iff]
  refine ker_eq_aux (fun hc ↦ funext (cast_val_eq_of_lift_sub_mem_span b' x y (h𝔫 (Ideal.Quotient.eq.1 hc))))
    (fun _ ↦ quotient_eq_iff_outer_fst_eq (by ac_rfl) x y) (fun h ↦ ?_)
  have he (z : modularBasisCoordinates D (m0 * M * v₁ * v')) :
      liftModularBasisVector b' z = σ (liftModularBasisVector b z) := by
    simp only [liftModularBasisVector, map_sum, map_zsmul, hb']
  dsimp only [fullQuotientProbe]
  rw [Ideal.Quotient.eq, he x, he y, ← map_sub, lift_eq_mul_middle_add_outer_shift rfl rfl b x,
    lift_eq_mul_middle_add_outer_shift rfl rfl b y, Prod.ext h.1 h.2, add_sub_add_right_eq_sub, ← mul_sub, key]

section Map
variable {K : Type} [Field K]

/-- The prefix quotient probe modulo a scaled residue kernel induces the same partition as the prime residue and outer digits. -/
theorem ker_prefix_probe_of_residue_map (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') b (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫}
    (hLocalSupportConstraint : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (prefixQuotientProbe b 𝔫 m0 M componentModulus v') =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (ι (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA hq hLocalSupportConstraint
  exact ker_prefix_aux b Ideal.mul_le_right _ fun x y ↦ by rw [mul_mem_ideal_mul_span_iff (by grind), RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Frobenius compatibility identifies the kernel of the twisted full quotient probe with the prime residue and outer digit kernel. -/
theorem ker_full_probe_of_frobenius (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫}
    (hLocalSupportConstraint : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (fullQuotientProbe b' 𝔫 m0 M) =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (ι (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA hq hLocalSupportConstraint
  have hP : P ≠ 0 := by rintro rfl; simpa using hσ 0
  exact ker_full_aux b b' σ hb' Ideal.mul_le_right _ fun x y ↦ by
    rw [map_mul, map_natCast, mul_mem_ideal_mul_span_iff (by grind), RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]

end Map

section Principal
variable [CharZero O]

/-- The prefix quotient probe for a principal modulus induces the partition determined by the reduced middle digits and outer digits. -/
theorem ker_prefix_probe_of_principal (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') b {N₀} (hN : N₀ ∣ M) {𝔫}
    (hLocalSupportConstraint : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (prefixQuotientProbe b 𝔫 m0 M componentModulus v') =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA hq hLocalSupportConstraint
  exact ker_prefix_aux b span_nat_mul_le_span_left _ fun x y ↦ by
    rw [nat_mul_mem_span_mul_iff, ← reduce_eq_iff_sub_mem b N₀]

open Ideal in
/-- The twisted full quotient probe for a principal ideal has the same kernel as the middle residue and outer digit probe. -/
theorem ker_full_probe_of_principal (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀}
    (hN : N₀ ∣ M) {𝔫} (hLocalSupportConstraint : 𝔫 = span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (fullQuotientProbe b' 𝔫 m0 M) =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA hq hLocalSupportConstraint
  exact ker_full_aux b b' σ hb' span_nat_mul_le_span_left _ fun x y ↦ by
    rw [map_mul, map_natCast, nat_mul_mem_span_mul_iff, mem_span_singleton, ← map_natCast σ, map_dvd_iff, ← mem_span_singleton,
      ← reduce_eq_iff_sub_mem b N₀]

end Principal

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
open Shukta DigitFiltrations ShuktaAnalysis.Field

open Nat in
/-- The integral lift is the prefix lift plus the prefix modulus times the tail lift. -/
theorem lift_eq_prefix_add_mul_tail {O} [CommRing O] {D : Type} [Fintype D] {componentModulus v' q : ℕ} [NeZero componentModulus] [NeZero v']
    [NeZero q] (hq : q = componentModulus * v') b (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = liftModularBasisVector b (lowerFrameTruncation componentModulus x) + (componentModulus : O) * liftModularBasisVector b (tailDigits componentModulus v' x) := by
  classical
  simp only [liftModularBasisVector, lowerFrameTruncation, tailDigits, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (x j).val / componentModulus < v' := Nat.div_lt_of_lt_mul ((ZMod.val_lt (x j)).trans_eq hq)
  simp only [ZMod.val_natCast, mod_eq_of_lt h, zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, ← add_mul,
    ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The automorphism assigned to a step, choosing the first automorphism only at the last step. -/
def stepAutomorphism R (τ₀ τ₁ : L ≃ₐ[ℚ] L) r := if r + 1 = R then τ₀ else τ₁

structure ShiftedLatticeFiltration (g : IsScaledIntegral) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → StepBoxUnion g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  field_equiv_apply_eq_pow : ∀ r τ' i, (S r τ').φ i = 1
  final_family_le_partition : ∀ r τ' i, (S r τ').f i ≤ n
  binary_eq_zero_of_ne_nonzero : ∀ τ' i, (S 0 τ').f i = 0
  middle_regime_residual : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  active_profile_step : ∀ r < R, ∀ i, (S (r + 1) (stepAutomorphism R τ₀ τ₁ r)).f i =
    (S r (stepAutomorphism R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  inactive_profile_unchanged : ∀ r < R, ∀ τ', τ' ≠ stepAutomorphism R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def ShiftedLatticeFiltration.mono {g : IsScaledIntegral} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ shiftDelta} (C : ShiftedLatticeFiltration g n R τ₀ τ₁ ϑ) (h : ϑ ≤ shiftDelta) :=
  { C with middle_regime_residual := fun r hr ↦ (C.middle_regime_residual r hr).trans h }

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

namespace ModulusTruncation

open ZMod in
def idealNormFiberEquiv {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    ZMod M × ZMod M₀ ≃ ZMod M × ZMod M₀ := by
  let f : ZMod M × ZMod M₀ → ZMod M × ZMod M₀ := fun (x, y) ↦
    (if x.val < M₀ then (y.val : ZMod M) else x, if x.val < M₀ then (x.val : ZMod M₀) else y)
  have hf : Function.Involutive f := by
    rintro ⟨x, y⟩
    by_cases hx : x.val < M₀
    · simp only [f, hx, ite_true, val_cast_of_lt hx, val_cast_of_lt ((val_lt y).trans_le h), val_lt, natCast_zmod_val]
    · simp [f, hx]
  exact hf.toPerm f

open Fintype in
/-- Keep a coordinate below the cutoff and use the uniform replacement above it. -/
theorem balanced_truncation_map {D} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M)
    {E : DigitSampleSpace → modularBasisCoordinates D M × modularBasisCoordinates D M₀} (hE : IsLocallyUniform E) :
    IsLocallyUniform fun ω j ↦ if ((E ω).1 j).val < M₀ then (((E ω).1 j).val : ZMod M₀) else (E ω).2 j :=
  let e := Equiv.arrowProdEquivProdArrow D (fun _ ↦ ZMod M) (fun _ ↦ ZMod M₀)
  (DigitProbabilityLemmas.locally_uniform_comp_equiv hE
    (e.symm.trans ((Equiv.piCongrRight fun _ ↦ idealNormFiberEquiv h).trans e))).snd

open Finset in
theorem card_filter_val_ge_eq_sub {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (univ.filter fun z : ZMod M ↦ M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  change (univ.filter fun z : Fin (n + 1) ↦ M₀ ≤ (z : ℕ)).card = _
  simpa [Fin.card_filter_val_lt, min_eq_right h] using Nat.eq_sub_of_add_eq
    (card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1)))) (fun z ↦ M₀ ≤ (z : ℕ)))

end ModulusTruncation

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

open Finset in
/-- Couples a uniform modular sample to a uniform sample of smaller modulus with a dimension dependent lift mismatch bound. -/
theorem exists_uniform_smaller_modulus_coupling (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : DigitSampleSpace → modularBasisCoordinates D M)
    (hX : IsLocallyUniform X) :
    ∃ X' : DigitSampleSpace → modularBasisCoordinates D M₀, IsLocallyUniform X' ∧
      uniformEventProb (fun o ↦ liftModularBasisVector b (X o) ≠ liftModularBasisVector b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := exists_uniform_indep_of_local (modularBasisCoordinates D M₀) hX.1
  refine ⟨_, ModulusTruncation.balanced_truncation_map h (locally_uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩), ?_⟩
  have hp (j : D) : uniformEventProb (fun o ↦ M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    rw [DigitProbabilityLemmas.event_prob_of_locally_uniform ((locally_uniform_pi_iff.1 hX).1 j) (fun z : ZMod M ↦ M₀ ≤ z.val),
      SharedLabelAssignment.uniformEventProb, ZMod.card, filter_congr_decidable,
      ModulusTruncation.card_filter_val_ge_eq_sub h, Nat.cast_sub h]
  refine (DigitProbability.uniform_event_prob_mono ?_).trans
    ((ModularCarryProb.uniformEventProb_exists_le_sum (fun j o ↦ M₀ ≤ (X o j).val)).trans_eq (by simp [hp]; ring))
  intro o he
  by_contra! hn
  exact he (sum_congr rfl fun j _ ↦ by simp only [hn j, ite_true, ZMod.val_cast_of_lt (hn j)])

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure PrimePowerResidueTower (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [base_modulus_ne_zero : NeZero B₀]
  [r_factor_ne_zero : NeZero R']
  π : ℕ → 𝓞 L
  piHouseBound : ℝ
  law : HasIntegralBasisBounds b c
  one_le_tower_exponent : 1 ≤ e
  one_le_pi_house_bound : 1 ≤ piHouseBound
  pi_house_le_bound : ∀ k, NumberField.house (π k : L) ≤ piHouseBound
  le_u : c ^ 4 * piHouseBound ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  scaled_r_modulus_le_base : c ^ 4 * piHouseBound * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  prime_power_dvd_base : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → DigitSampleSpace → modularBasisCoordinates D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : DigitSampleSpace → modularBasisCoordinates D B₀
  R : DigitSampleSpace → modularBasisCoordinates D ((q₀ : ℕ) ^ (2 * e * n) * R')
  rCopies : ℕ → DigitSampleSpace → modularBasisCoordinates D ((q₀ : ℕ) ^ (2 * e * n) * R')
  zCopies : ℕ → DigitSampleSpace → modularBasisCoordinates D B₀
  unitIntervalMeasure : IsLocallyUniform fun ω ↦ ((fun k : Fin n ↦ X k ω), Z ω, R ω, fun j : Fin N ↦ (rCopies j ω, zCopies j ω))

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

attribute [instance] base_modulus_ne_zero r_factor_ne_zero

abbrev u := (G.q₀ : ℕ) ^ G.e
abbrev s := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M k := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
/-- The prime power modulus of the original coordinate sample at a tower level. -/
abbrev inputModulus k := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
/-- The modulus of the terminal R sample and its replicated copies. -/
abbrev rModulus := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance ne_zero_level_modulus k : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance ne_zero_input_modulus k : NeZero (G.inputModulus k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance ne_zero_r_modulus : NeZero G.rModulus := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem tower_base_pos : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

/-- The product of tower coefficients from the specified level up to the tower height. -/
def suffixProduct k := ∏ j ∈ Finset.Ico k G.n, G.π j

/-- The sum of suffix products weighted by successive powers of the tower stride. -/
def weightedSuffixSum := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.suffixProduct k

/-- The backward modular recursion starting from the Z lift and multiplying each preceding result by the tower stride. -/
def largeResidueRec : ℕ → DigitSampleSpace → 𝓞 L
  | 0 => fun ω ↦ liftModularBasisVector b (G.Z ω)
  | j + 1 => fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.M (G.n - (j + 1)))
      (liftModularBasisVector b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * largeResidueRec j ω))

def has_nontrivial_field_element k := G.largeResidueRec (G.n - k)

/-- The backward modular recursion starting from a chosen terminal value and using the tower coefficients. -/
def smallResidueRec (top : DigitSampleSpace → 𝓞 L) : ℕ → DigitSampleSpace → 𝓞 L
  | 0 => top
  | j + 1 => fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.inputModulus (G.n - (j + 1)))
      (liftModularBasisVector b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * smallResidueRec top j ω))

def small top k := G.smallResidueRec top (G.n - k)

/-- The hybrid family using original coordinate lifts below the cut and large recursively constructed residues thereafter. -/
def largeHybrid (k j : ℕ) : DigitSampleSpace → 𝓞 L := if j < k then fun ω ↦ liftModularBasisVector b (G.X j ω) else G.has_nontrivial_field_element j

/-- The terminal R lift multiplied by a specified integer coefficient. -/
def scaledRTop (c₀ : ℤ) : DigitSampleSpace → 𝓞 L := fun ω ↦ (c₀ : 𝓞 L) * liftModularBasisVector b (G.R ω)

/-- The hybrid family using original lifts below the cut, small residues above it and the R lift at the terminal level. -/
def smallHybrid (c₀ : ℤ) (k j : ℕ) : DigitSampleSpace → 𝓞 L :=
  if j < k then fun ω ↦ liftModularBasisVector b (G.X j ω) else if j = G.n then fun ω ↦ liftModularBasisVector b (G.R ω) else G.small (G.scaledRTop c₀) j

end PrimePowerResidueTower
end ShuktaAnalysis.Field
end
noncomputable section
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

/-- The box sum of digit pattern evaluations on the original tower samples over all levels and automorphisms. -/
def inputEvaluation (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc.ω τ' (G.inputModulus k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) :=
  finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦ (J (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (G.X levelTwist.1)

/-- The box sum of digit pattern evaluations on the large recursive tower residues over all levels and automorphisms. -/
def largeEvaluation (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) :=
  finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦
    (J (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M levelTwist.1) (G.has_nontrivial_field_element levelTwist.1 o)

open Fintype in
structure IsAdmissiblePartitionPair (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (p₀ : LiftedFiltration L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  scale_capacity_bound : w.HasAccurateFieldWindow c sc g
  place_prime_eq_tower_prime : p₀.1.P = G.q₀
  twisted_pi_reduces_to_zero : ∀ k < G.n, p₀.1.ι (stepAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  base_prime_le_T : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  tower_height_le_depth_succ : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (card w.D : ℝ) ≤ sc.T
  tower_factor_lower_bound : sc.T ^ c ≤ (G.u : ℝ)
  tower_carry_error_le_tau : 8 * ((G.n : ℝ) + 1) * (card w.D : ℝ) / G.u ≤ sc.τ
  prime_power_error_le_tau_eighth : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) ≤ sc.τ / 8
  r_modulus_lower_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.rModulus : ℝ)
  size_le : ((G.n : ℝ) + 2) * (card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ sc.T
  lift_error_pos : 0 < e₀
  share : ((G.n : ℝ) + 1) * (card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  total_lift_error_le_scale : 60 * ((G.n : ℝ) + 1) * (card w.D : ℝ) * e₀ ≤ sc.e
  one_le_lift_capacity : 1 ≤ G₀
  log_lift_ratio_le_T : Real.log (G₀ / e₀) ≤ sc.T
  lift_capacity_le_scale : 50 * w.fieldConstant * (((G.n : ℝ) + 1) * (card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  two_stage_error_le_scale : 3600 * ((G.n : ℝ) + 1) * (card w.D : ℝ) * e₀ ≤ sc.e
  two_stage_capacity_le_scale : (50 * w.fieldConstant * (((G.n : ℝ) + 1) * (card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

def signedRelRank k : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a ↦ a) (fun j ↦ k + 1 + j)

/-- The dependent tuple of original tower coordinate samples strictly below the cut. -/
abbrev LowerInputs k := (a : {i : Fin G.n // (i : ℕ) < k}) → modularBasisCoordinates D (G.inputModulus a.1)

/-- The original tower coordinates strictly above the cut together with the terminal Z and R coordinates. -/
abbrev UpperInputs k :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → modularBasisCoordinates D (G.inputModulus a.1)) × modularBasisCoordinates D G.B₀ × modularBasisCoordinates D G.rModulus

def low k (ω : DigitSampleSpace) : LowerInputs G k := fun a ↦ G.X a.1 ω

def high k (ω : DigitSampleSpace) : UpperInputs G k := (fun a ↦ G.X a.1 ω, G.Z ω, G.R ω)

/-- The modulus for each original or large recursive coordinate away from the selected tower level. -/
def largeSideModulus k : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a ↦ G.inputModulus a) (fun j ↦ G.M (k + 1 + j))

instance ne_zero_large_side_modulus k (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (largeSideModulus G k γ) := by
  rcases γ with a | j
  · exact G.ne_zero_input_modulus _
  · exact G.ne_zero_level_modulus _

/-- The modular coordinates of a large hybrid value at a level distinct from the chosen cut. -/
def largeSideSample k γ : DigitSampleSpace → modularBasisCoordinates D (largeSideModulus G k γ) :=
  fun ω ↦ reduceBasisCoords b (largeSideModulus G k γ) (G.largeHybrid k (signedRelRank G k γ) ω)

/-- The modulus for each small hybrid coordinate away from the cut, using the R modulus at the terminal level. -/
def smallSideModulus k : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a ↦ G.inputModulus a) (fun j ↦ if k + 1 + (j : ℕ) < G.n then G.inputModulus (k + 1 + j) else G.rModulus)

instance ne_zero_small_side_modulus k (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (smallSideModulus G k γ) := by
  rcases γ with a | j
  · exact G.ne_zero_input_modulus _
  · simp [smallSideModulus]
    split_ifs
    · exact G.ne_zero_input_modulus _
    · exact G.ne_zero_r_modulus

/-- The modular coordinates of a small hybrid value away from the selected cut. -/
def smallSideSample (c₀ : ℤ) (k : ℕ) γ : DigitSampleSpace → modularBasisCoordinates D (smallSideModulus G k γ) :=
  fun ω ↦ reduceBasisCoords b (smallSideModulus G k γ) (G.smallHybrid c₀ k (signedRelRank G k γ) ω)

end ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
end
noncomputable section
namespace ShuktaAnalysis.Field
namespace MixedRadixCoordinates

open ZMod in
/-- The mixed radix equivalence sending two residues to their combined residue modulo the product. -/
private theorem mixed_radix_digits {s m n : ℕ} [NeZero s] [NeZero m] (hm : s * m = n) (x : ℕ) (y : ZMod m) :
    let z := ((x + s * y.val : ℕ) : ZMod n)
    ((z.val : ZMod s), ((z.val / s : ℕ) : ZMod m)) = ((x : ZMod s), y + ((x / s : ℕ) : ZMod m)) := by
  subst n
  dsimp only
  rw [val_natCast]
  apply Prod.ext
  · simp [natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (dvd_mul_right s m)]
  · rw [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (NeZero.pos s)]
    simp [add_comm]

variable {D : Type}

open ZMod in
/-- The coordinatewise mixed radix equivalence combining two modular basis vectors into one vector of product modulus. -/
def combineBasisDigitsEquiv [Fintype D] [DecidableEq D] (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') : modularBasisCoordinates D s × modularBasisCoordinates D m ≃ modularBasisCoordinates D m' :=
  letI : NeZero m' := hm ▸ inferInstanceAs (NeZero (s * m))
  (Equiv.ofBijective _ (ModularSampleArithmetic.bijective_prefix_tail_digits D s m hm.symm)).symm

end MixedRadixCoordinates
end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
namespace ResidueRecursion
variable {b : Module.Basis D ℤ (𝓞 L)}

variable {c} (G : PrimePowerResidueTower b c)

theorem large_at_height_eq_lift_Z ω : G.has_nontrivial_field_element G.n ω = liftModularBasisVector b (G.Z ω) := by
  simp [has_nontrivial_field_element, largeResidueRec]

theorem large_eq_lift_step {k} (hk : k < G.n) ω :
    G.has_nontrivial_field_element k ω = liftModularBasisVector b (reduceBasisCoords b (G.M k) (liftModularBasisVector b (G.X k ω) + (G.s : 𝓞 L) * G.has_nontrivial_field_element (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  simp [has_nontrivial_field_element, h, largeResidueRec]
  grind

theorem small_at_height_eq_top top : G.small top G.n = top := by
  simp [small, smallResidueRec]

theorem small_eq_lift_step top {k} (hk : k < G.n) ω :
    G.small top k ω = liftModularBasisVector b (reduceBasisCoords b (G.inputModulus k) (liftModularBasisVector b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  simp [small, h, smallResidueRec]
  grind

theorem level_modulus_at_height_eq_base : G.M G.n = G.B₀ := by
  grind

theorem level_modulus_eq_stride_mul_next {k} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  rw [← mul_assoc, ← pow_add]
  grind

theorem input_modulus_eq_u_mul_next k : G.inputModulus k = G.u * G.M (k + 1) := by
  grind

theorem stride_eq_u_mul_u : G.s = G.u * G.u := by
  ring

theorem stride_dvd_input_modulus k : G.s ∣ G.inputModulus k := by
  rw [input_modulus_eq_u_mul_next G, stride_eq_u_mul_u G]
  exact mul_dvd_mul_left _ (G.prime_power_dvd_base.mul_left _)

theorem lift_reduce_large_apply {k} (hk : k ≤ G.n) ω : liftModularBasisVector b (reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω)) = G.has_nontrivial_field_element k ω := by
  rcases hk.eq_or_lt with rfl | h
  · rw [level_modulus_at_height_eq_base G, large_at_height_eq_lift_Z G, reduce_basis_coords_lift]
  · rw [large_eq_lift_step G h ω, reduce_basis_coords_lift]

/-- A backward recursion is determined by its tail inputs and terminal data. -/
private theorem residue_determined_by_tail {A : Type} {T : DigitSampleSpace → A} {f : ℕ → DigitSampleSpace → 𝓞 L}
    (h₀ : IsDeterminedBy (f G.n) T)
    (hs : ∀ i < G.n, ∀ o p, G.X i o = G.X i p → f (i + 1) o = f (i + 1) p → f i o = f i p)
    {k} (hk : k ≤ G.n) :
    IsDeterminedBy (f k) (fun o ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j o), T o)) := by
  intro o p h
  refine Nat.decreasingInduction' (P := fun i ↦ f i o = f i p) (fun i hi hki ih ↦ ?_) hk (h₀ o p (congrArg Prod.snd h))
  exact hs i hi o p (congrFun (congrArg Prod.fst h) ⟨⟨i, hi⟩, hki⟩) ih

private theorem large_residue_determined_by_tail {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.has_nontrivial_field_element k)
      (fun o ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j o), G.Z o)) :=
  residue_determined_by_tail G (fun o p h ↦ by simp only [large_at_height_eq_lift_Z, h])
    (fun i hi o p hX hf ↦ by simp only [large_eq_lift_step G hi, hX, hf]) hk

/-- Each small recursive residue with scaled R terminal value depends only on the remaining coordinates and R. -/
theorem small_factors_through_tail_R c₀ {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.small (G.scaledRTop c₀) k) (fun ω ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j ω), G.R ω)) :=
  residue_determined_by_tail G (fun o p h ↦ by simp only [small_at_height_eq_top, scaledRTop, h])
    (fun i hi o p hX hf ↦ by simp only [small_eq_lift_step G _ hi, hX, hf]) hk

def eraseSelectedCoordinates {k} hk :=
  fun ω : DigitSampleSpace ↦ ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} ↦ G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω))

theorem uniform_tower_input {k} (hk : k < G.n) : IsLocallyUniform (G.X k) :=
  (locally_uniform_pi_iff.1 G.unitIntervalMeasure.joint_uniform_fst).1 ⟨k, hk⟩

theorem indep_input_and_rest {k} (hk : k < G.n) : Indep (G.X k) (eraseSelectedCoordinates G hk) :=
  (DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n ↦
      modularBasisCoordinates D (G.inputModulus j)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)) :
    IsLocallyUniform (commonRefinement (G.X k) (eraseSelectedCoordinates G hk))).indep_generated_of_disjoint_supports

/-- The input at a level is independent of the modular coordinates of the next large residue. -/
theorem indep_input_large_succ_coords {k} (hk : k < G.n) :
    Indep (G.X k) (fun ω ↦ reduceBasisCoords b (G.M (k + 1)) (G.has_nontrivial_field_element (k + 1) ω)) :=
  (indep_input_and_rest G hk).mono (DigitProbabilityLemmas.determined_by_refl _) fun o p h ↦
    congrArg (reduceBasisCoords b (G.M (k + 1))) (large_residue_determined_by_tail G hk o p
      (Prod.ext (funext fun j ↦ congrFun (congrArg Prod.fst h) ⟨j.1, by
        intro e
        have := j.2
        simp_all⟩) (congrArg (·.2.1) h)))

/-- The input at a level is independent of the next small recursive residue. -/
theorem indep_input_small_succ c₀ {k} (hk : k < G.n) : Indep (G.X k) (G.small (G.scaledRTop c₀) (k + 1)) :=
  (indep_input_and_rest G hk).mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h ↦ by
    simp only [eraseSelectedCoordinates, Prod.mk.injEq] at h
    exact small_factors_through_tail_R G c₀ (k := k + 1) (by omega) ω ω' (Prod.ext (funext fun j ↦ congrFun h.1 ⟨j.1, fun e ↦ by have := j.2; simp_all⟩) h.2.2.1)

end ResidueRecursion
end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

namespace MixedRadixCoordinates

end MixedRadixCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

open ResidueRecursion in
/-- The large recursive residue at each valid tower level has uniform modular coordinates. -/
theorem uniform_large_coords {k} (hk : k ≤ G.n) : IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω)) := by
  induction d : G.n - k generalizing k with
  | zero =>
    have e : k = G.n := by omega
    subst k
    simp only [large_at_height_eq_lift_Z]
    exact uniform_reduce_of_eq b (level_modulus_at_height_eq_base G).symm
      (by simpa only [reduce_basis_coords_lift] using G.unitIntervalMeasure.snd.joint_uniform_fst)
  | succ d ih =>
    have hk' : k < G.n := by omega
    have hY := ih (k := k + 1) (by omega) (by omega)
    have hM := (level_modulus_eq_stride_mul_next G hk').symm
    have hs := stride_dvd_input_modulus G k
    have ⟨hu, hi⟩ := Indep.shearTransform hY (indep_input_large_succ_coords G hk').symm
      (fun x ↦ Equiv.addRight fun j ↦ (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1))))
    have hlow : IsLocallyUniform (fun o j ↦ ((G.X k o j).val : ZMod G.s)) := by
      let f := ZMod.castHom hs (ZMod G.s)
      have hf := (uniform_tower_input G hk').comp (equal_fiber_sizes_of_surjective_add_hom
        (f.toAddMonoidHom.compLeft D) (ZMod.castHom_surjective hs).comp_left)
      change IsLocallyUniform (fun o j ↦ f (G.X k o j)) at hf
      simpa only [f, ZMod.castHom_apply, ZMod.cast_eq_val] using hf
    have hP := locally_uniform_pair_iff.2 ⟨hlow, hu, hi.symm.mono
      (fun _ _ h ↦ congrArg (fun x j ↦ ((x j).val : ZMod G.s)) h)
      (DigitProbabilityLemmas.determined_by_refl _)⟩
    let e := (MixedRadixCoordinates.combineBasisDigitsEquiv (D := D) G.s _ _ hM).symm
    convert DigitProbabilityLemmas.locally_uniform_comp_equiv hP e.symm using 1
    funext ω
    apply e.injective
    rw [Equiv.apply_symm_apply, large_eq_lift_step G hk' ω, reduce_basis_coords_lift]
    apply (Equiv.arrowProdEquivProdArrow D _ _).symm.injective
    funext j
    dsimp [e, Equiv.arrowProdEquivProdArrow, MixedRadixCoordinates.combineBasisDigitsEquiv, lowerFrameTruncation, tailDigits]
    have hr := congrArg (fun y ↦ b.repr y j) (lift_reduce_large_apply G hk' ω)
    simp only [basis_repr_lift_modular_vector] at hr
    simp only [reduceBasisCoords, map_add, Finsupp.add_apply, basis_repr_lift_modular_vector,
      ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply]
    rw [← hr]
    simpa only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using
      MixedRadixCoordinates.mixed_radix_digits hM (G.X k ω j).val
        (reduceBasisCoords b (G.M (k + 1)) (G.has_nontrivial_field_element (k + 1) ω) j)

theorem large_factors_through_tail_Z {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.has_nontrivial_field_element k) (fun ω ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j ω), G.Z ω)) :=
  ResidueRecursion.large_residue_determined_by_tail G hk

theorem lift_reduce_large_eq {k} (hk : k ≤ G.n) : (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω))) = G.has_nontrivial_field_element k :=
  funext (ResidueRecursion.lift_reduce_large_apply G hk)

open ResidueRecursion in
/-- The probability that a large recursive step undergoes modular wraparound is at most the basis dimension divided by u. -/
theorem prob_large_step_failure_le {k : ℕ} (hk : k < G.n) :
    uniformEventProb (fun ω ↦ G.has_nontrivial_field_element k ω ≠ liftModularBasisVector b (G.X k ω) + (G.s : 𝓞 L) * G.has_nontrivial_field_element (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have hu : (G.u : ℝ) ≠ 0 := by exact_mod_cast (pow_pos G.q₀.2.pos G.e).ne'
  refine (DigitProbability.fin_prob_congr fun ω ↦ ?_).trans_le ((ModularKernelLifts.scaled_lift_wrap_prob_le b (X₁ := G.X k) (T := fun _ ↦ 0)
    (level_modulus_eq_stride_mul_next G hk) (stride_dvd_input_modulus G k) (G.uniform_large_coords (k := k + 1) hk)
    ((indep_input_large_succ_coords G hk).symm.mono (DigitProbabilityLemmas.determined_by_refl _) fun _ _ h ↦ by rw [h])).trans_eq ?_)
  · rw [translateModularCoords, reduce_basis_coords_zero, add_zero, lift_reduce_large_apply G hk, ← large_eq_lift_step G hk]
  · rw [div_eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne _)) hu, input_modulus_eq_u_mul_next, level_modulus_eq_stride_mul_next G hk,
      stride_eq_u_mul_u]
    push_cast
    ring

open ResidueRecursion in
/-- The small residue coordinates are uniform when the terminal multiplier is zero or one. -/
theorem uniform_small_coords {c₀} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) :
    IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.inputModulus k) (G.small (G.scaledRTop c₀) k ω)) := by
  simp only [small_eq_lift_step G _ hk, reduce_basis_coords_lift, reduce_basis_coords_add]
  exact (Indep.shearTransform (uniform_tower_input G hk) (indep_input_small_succ G c₀ hk)
    (fun y : 𝓞 L ↦ Equiv.addRight (reduceBasisCoords b (G.inputModulus k) (G.π k * y)))).1

theorem lift_reduce_small_eq {c₀} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) :
    (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.inputModulus k) (G.small (G.scaledRTop c₀) k ω))) = G.small (G.scaledRTop c₀) k := by
  funext ω
  rw [ResidueRecursion.small_eq_lift_step G _ hk ω, reduce_basis_coords_lift b]

private theorem scaled_pi_house_ge_one : 1 ≤ c ^ 4 * G.piHouseBound :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.one_le_pi_house_bound

private theorem r_modulus_cast_le_base : (G.rModulus : ℝ) ≤ G.B₀ :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (scaled_pi_house_ge_one G)).trans G.scaled_r_modulus_le_base

private theorem pi_house_le_stride : G.piHouseBound ≤ (G.s : ℝ) :=
  (le_mul_of_one_le_left (by linarith [G.one_le_pi_house_bound]) (one_le_pow₀ G.law.one_le)).trans
    (G.le_u.trans (Nat.cast_le.2 (Nat.pow_le_pow_right G.q₀.2.pos (by omega))))

private theorem small_step_capacity {k} (hk : k < G.n) :
    c ^ 4 * G.piHouseBound * ((if k + 1 < G.n then G.inputModulus (k + 1) else G.rModulus : ℕ) : ℝ) * G.u ≤ G.inputModulus k := by
  split_ifs with h
  · have e : (G.inputModulus k : ℝ) = (G.u : ℝ) * G.inputModulus (k + 1) * G.u := by
      simp only [inputModulus, u, Nat.cast_mul, Nat.cast_pow, show G.n - k - 1 = G.n - (k + 1) - 1 + 1 by omega, pow_succ]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right G.le_u (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rw [show (G.inputModulus k : ℝ) = G.B₀ * G.u by grind]
    exact mul_le_mul_of_nonneg_right G.scaled_r_modulus_le_base (Nat.cast_nonneg _)

open Nat in
private theorem translate_wrap_prob_le {k} (hk : k < G.n) {a : 𝓞 L} {t : DigitSampleSpace → 𝓞 L} (ht : Indep (G.X k) t)
    {H : ℝ} {M : ℕ} (ha : NumberField.house (a : L) ≤ H) (hB : ∀ ω, (basisCoeffMaxAbs b (t ω) : ℝ) ≤ M)
    (hKu : c ^ 4 * H * M * G.u ≤ G.inputModulus k) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (G.X k ω) (a * t ω)) ≠
      liftModularBasisVector b (G.X k ω) + a * t ω) ≤ 1 / (G.u : ℝ) := by
  have hc := G.law.one_le
  have hH := (NumberField.house_nonneg _).trans ha
  refine (GaloisShuktaAnalysis.FrobeniusPairingEstimates.ResiduePreservingResampling.prob_lift_translate_ne_add_le b
    (ResidueRecursion.uniform_tower_input G hk) (ht.mono (DigitProbabilityLemmas.determined_by_refl _)
      (DigitProbabilityLemmas.determined_by_of_comp _ (a * ·))) (B := c ^ 3 * H * M) fun ω j ↦
      (abs_basis_coeff_le_max b _ j).trans ((G.law.basis_max_coeff_mul_le a _).trans (by gcongr; exact_mod_cast hB ω))).trans ?_
  rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos (G.inputModulus k)) (by exact_mod_cast pow_pos G.q₀.2.pos G.e)]
  have h := G.law.card_le
  calc _ ≤ c * (c ^ 3 * H * M) * G.u := by gcongr
    _ ≤ _ := by linarith

open ResidueRecursion in
/-- The probability that the small recursion differs from its unreduced step is at most the reciprocal of u. -/
theorem prob_small_step_failure_le {c₀} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) :
    uniformEventProb (fun ω ↦ G.small (G.scaledRTop c₀) k ω ≠ liftModularBasisVector b (G.X k ω) + G.π k * G.small (G.scaledRTop c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  refine (DigitProbabilityLemmas.fin_prob_congr fun ω ↦ ?_).trans_le
    (G.translate_wrap_prob_le hk (indep_input_small_succ G c₀ hk)
      (G.pi_house_le_bound k) ?_ (small_step_capacity G hk))
  · rw [small_eq_lift_step G _ hk ω, reduce_basis_coords_add, reduce_basis_coords_lift]
    rfl
  · intro ω
    split_ifs with h
    · rw [small_eq_lift_step G _ h ω]
      exact_mod_cast (basis_max_coeff_lift_lt_modulus b _).le
    · rw [show k + 1 = G.n by omega, small_at_height_eq_top G]
      rcases hc with rfl | rfl <;> simp only [scaledRTop, Int.cast_zero, Int.cast_one, zero_mul, one_mul]
      · norm_cast; simp [basisCoeffMaxAbs]
      · exact_mod_cast (basis_max_coeff_lift_lt_modulus b (G.R ω)).le

end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

namespace SplitInputProjections

/-- The complete tuple of original inputs, terminal samples and replicated terminal pairs in a residue tower. -/
abbrev TowerInputTuple :=
  ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.B₀ × modularBasisCoordinates D G.rModulus × (Fin G.N → modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀)

def proj k (hk : k < G.n) : TowerInputTuple G →+ modularBasisCoordinates D (G.inputModulus k) × LowerInputs G k × UpperInputs G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a ↦ t.1 a.1, (fun a ↦ t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

open Function in
/-- The additive projection onto the selected input and the lower and upper tuples is surjective. -/
theorem split_projection_surjective k hk : Surjective (proj G k hk) := by
  rintro ⟨x, hObjectiveNonneg, f1, z, r⟩
  refine ⟨(update (fun i ↦ if h : (i : ℕ) < k then hObjectiveNonneg ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · grind
  grind

private theorem small_hybrid_ge (c₀ : ℤ) {k j} (h : k ≤ j) (hj : j ≤ G.n) :
    G.smallHybrid c₀ k j = if j < G.n then G.small (G.scaledRTop c₀) j else fun ω ↦ liftModularBasisVector b (G.R ω) := by
  rw [smallHybrid, ite_eq_right (Nat.not_lt.2 h)]
  split_ifs <;> first | rfl | omega

theorem large_side_sample_inl {k} (a : Fin k) : largeSideSample G k (.inl a) = G.X a := by
  funext ω
  simp [largeSideSample, largeSideModulus, signedRelRank, largeHybrid, a.2, reduce_basis_coords_lift]

theorem small_side_sample_inl (c₀ : ℤ) {k : ℕ} a : smallSideSample G c₀ k (.inl a) = G.X a := by
  funext ω
  simp [smallSideSample, smallSideModulus, signedRelRank, smallHybrid, a.2, reduce_basis_coords_lift]

open Nat in
theorem modulus_product_pos : 0 < G.S * G.u * G.B₀ * G.rModulus :=
  mul_pos (mul_pos (mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.tower_base_pos)
    (pos_of_ne_zero (NeZero.ne _))

theorem input_modulus_le_product i : G.inputModulus i ≤ G.S * G.u * G.B₀ * G.rModulus := (Nat.mul_le_mul_right _ (by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega)).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

open Fintype in
/-- Bounds the size of any dependent input subfamily by the tower modulus product raised to the corresponding dimension. -/
theorem card_input_subfamily_le_product_pow (p : Fin G.n → Prop) [DecidablePred p] :
    card ((a : {i : Fin G.n // p i}) → modularBasisCoordinates D (G.inputModulus a.1)) ≤
      (G.S * G.u * G.B₀ * G.rModulus) ^ (card D * card {i : Fin G.n // p i}) := by
  rw [card_pi, pow_mul, ← Finset.card_univ]
  exact Finset.prod_le_pow_card _ _ _ fun a _ ↦ by
    rw [card_fun, ZMod.card]
    exact Nat.pow_le_pow_left (input_modulus_le_product G _) _

open Fintype in
theorem card_terminal_pair_le_product_pow :
    card (modularBasisCoordinates D G.B₀) * card (modularBasisCoordinates D G.rModulus) ≤ (G.S * G.u * G.B₀ * G.rModulus) ^ card D := by
  rw [card_fun, card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (modulus_product_pos G) ⟨G.S * G.u, by ring⟩) _

end SplitInputProjections

theorem uniform_pair_and_remaining_selected {k} (hk : k < G.n) : IsLocallyUniform (fun ω ↦ (G.X k ω, low G k ω, high G k ω)) :=
  G.unitIntervalMeasure.comp (equal_fiber_sizes_of_surjective_add_hom (SplitInputProjections.proj G k hk) (SplitInputProjections.split_projection_surjective G k hk))

theorem large_side_inl_factors_through_low {k} (hk : k < G.n) (a : Fin k) : IsDeterminedBy (largeSideSample G k (.inl a)) (low G k) := by
  rw [SplitInputProjections.large_side_sample_inl]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, (a.2)⟩

theorem small_side_inl_factors_through_low (c₀ : ℤ) {k} (hk : k < G.n) a :
    IsDeterminedBy (smallSideSample G c₀ k (.inl a)) (low G k) := by
  rw [SplitInputProjections.small_side_sample_inl]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, (a.2)⟩

theorem large_side_inr_factors_through_high {k} (hk : k < G.n) (j : Fin (G.n - k)) : IsDeterminedBy (largeSideSample G k (.inr j)) (high G k) := by
  intro ω ω' e
  apply congrArg (reduceBasisCoords b _)
  change G.largeHybrid k (k + 1 + j) ω = G.largeHybrid k (k + 1 + j) ω'
  rw [largeHybrid, ite_eq_right (by omega)]
  exact G.large_factors_through_tail_Z (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω'
    (Prod.ext (funext fun i ↦ congrFun (congrArg Prod.fst e) ⟨i.1, by omega⟩) (congrArg (·.2.1) e))

theorem small_side_inr_factors_through_high (c₀ : ℤ) {k} (hk : k < G.n) j :
    IsDeterminedBy (smallSideSample G c₀ k (.inr j)) (high G k) := by
  intro ω ω' e
  apply congrArg (reduceBasisCoords b _)
  change G.smallHybrid c₀ k (k + 1 + j) ω = G.smallHybrid c₀ k (k + 1 + j) ω'
  rw [SplitInputProjections.small_hybrid_ge G c₀ (by omega) (by omega)]
  split_ifs
  · exact ResidueRecursion.small_factors_through_tail_R G c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω'
      (Prod.ext (funext fun i ↦ congrFun (congrArg Prod.fst e) ⟨i.1, by omega⟩) (congrArg (·.2.2) e))
  · exact congrArg (liftModularBasisVector b) (congrArg (·.2.2) e)

theorem uniform_large_side_sample {k} (hk : k < G.n) γ : IsLocallyUniform (largeSideSample G k γ) := by
  rcases γ with a | j
  · rw [SplitInputProjections.large_side_sample_inl]
    exact ResidueRecursion.uniform_tower_input G (by omega)
  · change IsLocallyUniform (fun ω ↦ reduceBasisCoords b _ (G.largeHybrid k (k + 1 + j) ω))
    rw [largeHybrid, ite_eq_right (by omega)]
    exact G.uniform_large_coords (by omega)

open SplitInputProjections in
/-- Each small side sample is uniform when the terminal multiplier is zero or one. -/
theorem uniform_small_side_sample {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) γ :
    IsLocallyUniform (smallSideSample G c₀ k γ) := by
  rcases γ with a | j
  · rw [small_side_sample_inl]
    exact ResidueRecursion.uniform_tower_input G (by omega)
  · change IsLocallyUniform (fun ω ↦ reduceBasisCoords b _ (G.smallHybrid c₀ k (k + 1 + j) ω))
    rw [small_hybrid_ge G c₀ (by omega) (by omega)]
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [ite_eq_left ht]
      exact uniform_reduce_of_eq b (by simp [smallSideModulus, ht]) (G.uniform_small_coords hc ht)
    · rw [ite_eq_right ht]
      exact uniform_reduce_of_eq b (q := G.rModulus) (by simp [smallSideModulus, ht])
        (by simpa only [reduce_basis_coords_lift] using G.unitIntervalMeasure.snd.snd.joint_uniform_fst)

open SplitInputProjections in
/-- Lifting a large side sample recovers the corresponding large hybrid value. -/
theorem lift_large_side_eq_hybrid {k} (hk : k < G.n) γ :
    (fun ω ↦ liftModularBasisVector b (largeSideSample G k γ ω)) = G.largeHybrid k (signedRelRank G k γ) := by
  rcases γ with a | j
  · simp [large_side_sample_inl, signedRelRank, largeHybrid, a.2] <;> rfl
  · simp only [largeSideSample, signedRelRank, Sum.elim_inr]
    rw [largeHybrid, ite_eq_right (by omega)]
    exact G.lift_reduce_large_eq (by omega)

open SplitInputProjections in
/-- Lifting a small side sample recovers the corresponding small hybrid value for either permitted terminal multiplier. -/
theorem lift_small_side_eq_hybrid {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) γ :
    (fun ω ↦ liftModularBasisVector b (smallSideSample G c₀ k γ ω)) = G.smallHybrid c₀ k (signedRelRank G k γ) := by
  rcases γ with a | j
  · simp [small_side_sample_inl, signedRelRank, smallHybrid, a.2] <;> rfl
  · funext ω
    simp only [smallSideSample, signedRelRank, Sum.elim_inr]
    rw [small_hybrid_ge G c₀ (by omega) (by omega)]
    split_ifs with ht
    · rw [show smallSideModulus G k (.inr j) = G.inputModulus (k + 1 + j) by simp [smallSideModulus, ht]]
      exact congrFun (G.lift_reduce_small_eq hc ht) ω
    · rw [show smallSideModulus G k (.inr j) = G.rModulus by simp [smallSideModulus, ht], reduce_basis_coords_lift]

open Fintype in
/-- Bounds the cardinality of any input subfamily using the tower modulus product and tower height. -/
theorem card_lower_inputs_le_pow (p : Fin G.n → Prop) [DecidablePred p] :
    card ((a : {i : Fin G.n // p i}) → modularBasisCoordinates D (G.inputModulus a.1)) ≤
      (G.S * G.u * G.B₀ * G.rModulus) ^ (card D * G.n) :=
  (SplitInputProjections.card_input_subfamily_le_product_pow G p).trans
    (Nat.pow_le_pow_right (SplitInputProjections.modulus_product_pos G) (Nat.mul_le_mul_left _ ((card_subtype_le _).trans_eq (card_fin _))))

open Fintype in
/-- Bounds the cardinality of the upper input tuple by a power of the tower modulus product. -/
theorem card_upper_inputs_le_pow k :
    card (UpperInputs G k) ≤ (G.S * G.u * G.B₀ * G.rModulus) ^ (card D * (G.n + 1)) := by
  rw [card_prod, card_prod, Nat.mul_succ, pow_add]
  exact Nat.mul_le_mul (card_lower_inputs_le_pow G _) (SplitInputProjections.card_terminal_pair_le_product_pow G)

end ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L} {G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant}
  {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

namespace ResidueTowerBounds

variable (w) in
theorem one_le_card_basis_index : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.binaryFormBasisPolynomial 1).index_nonempty)

theorem kl_term_le_sub_and_eq_iff (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {t}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (Real.log_natCast_nonneg _)).trans hF.size_le

open Real in
theorem pow_le_exp_mul_bound (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.rModulus) ^ m : ℕ) : ℝ) ≤ exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by exact_mod_cast SplitInputProjections.modulus_product_pos G
  rw [Nat.cast_pow, ← exp_log hP, ← exp_nat_mul, exp_le_exp]
  exact kl_term_le_sub_and_eq_iff hF hm

theorem dim_mul_log_le_T_of_le_product (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {x} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.rModulus) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc _ ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) :=
        by gcongr
    _ ≤ sc.T := kl_term_le_sub_and_eq_iff hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith))

theorem log_one_add_sum_le_add_log (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {h} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  (Real.log_le_log (by positivity) hh).trans (by simpa using kl_term_le_sub_and_eq_iff hF (t := 1) (by nlinarith [one_le_card_basis_index w]))

variable (G) in
theorem r_modulus_le_base : G.rModulus ≤ G.B₀ :=
  Nat.cast_le.1 (r_modulus_cast_le_base G)

variable (G) in
theorem base_le_input_modulus a : G.B₀ ≤ G.inputModulus a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem one_add_stride_le_size_product (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.rModulus := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := by bound
  have hm := Nat.mul_le_mul hsS ((Nat.pow_le_pow_right hq G.one_le_tower_exponent).trans' (by simpa using G.q₀.2.two_le) : 2 ≤ G.u)
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  exact (by linarith : 1 + G.s ≤ G.S * G.u).trans (Nat.le_of_dvd (SplitInputProjections.modulus_product_pos G) ⟨G.B₀ * G.rModulus, by ring⟩)

variable (G) in
theorem base_le_level_modulus (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)
end ResidueTowerBounds
open ResidueTowerBounds

private theorem large_side_cases {P : ℕ → Prop} {k} γ (hI : ∀ i, P (G.inputModulus i)) (hM : ∀ i, P (G.M i)) : P (largeSideModulus G k γ) := by
  rcases γ with a | j; exacts [hI a, hM _]

private theorem small_side_cases {P : ℕ → Prop} {k} γ (hI : ∀ i, P (G.inputModulus i)) (hR : P G.rModulus) : P (smallSideModulus G k γ) := by
  rcases γ with a | j
  · exact hI a
  · dsimp only [smallSideModulus, Sum.elim_inr]
    split_ifs
    exacts [hI _, hR]

/-- Every large side modulus satisfies the required lower bound in terms of the scale and digit depth. -/
theorem scale_lower_bound_le_large_side_modulus (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n) γ :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (largeSideModulus G k γ : ℝ) :=
  hF.r_modulus_lower_bound.trans (Nat.cast_le.mpr (large_side_cases (P := (G.rModulus ≤ ·)) γ (fun a ↦ (r_modulus_le_base G).trans (base_le_input_modulus G a))
    fun i ↦ (r_modulus_le_base G).trans (base_le_level_modulus G i)))

/-- Every small side modulus satisfies the required lower bound in terms of the scale and digit depth. -/
theorem scale_lower_bound_le_small_side_modulus (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n)
    γ : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (smallSideModulus G k γ : ℝ) :=
  hF.r_modulus_lower_bound.trans (Nat.cast_le.mpr (small_side_cases (P := (G.rModulus ≤ ·)) γ (fun a ↦ (r_modulus_le_base G).trans (base_le_input_modulus G a)) le_rfl))

theorem dim_mul_log_input_modulus_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) k :
    (Fintype.card w.D : ℝ) * Real.log (G.inputModulus k) ≤ sc.T :=
  dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (SplitInputProjections.input_modulus_le_product G k)

/-- The dimension times the logarithm of every large side modulus is bounded by T. -/
theorem dim_mul_log_large_side_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n) γ :
    (Fintype.card w.D : ℝ) * Real.log (largeSideModulus G k γ) ≤ sc.T :=
  large_side_cases (P := fun m ↦ (Fintype.card w.D : ℝ) * Real.log m ≤ sc.T) γ (dim_mul_log_input_modulus_le_T hF) fun m ↦
    dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (by
      have hq := G.q₀.2.pos
      have hu : 1 ≤ G.u := Nat.one_le_pow _ _ hq
      have hr : 1 ≤ G.rModulus := NeZero.pos G.rModulus
      exact le_trans (show G.M m ≤ G.S * G.B₀ by bound) (by grw [← hu, ← hr]; simp))

/-- The dimension times the logarithm of every small side modulus is bounded by T. -/
theorem dim_mul_log_small_side_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n)
    γ : (Fintype.card w.D : ℝ) * Real.log (smallSideModulus G k γ) ≤ sc.T :=
  small_side_cases (P := fun m ↦ (Fintype.card w.D : ℝ) * Real.log m ≤ sc.T) γ (dim_mul_log_input_modulus_le_T hF)
    (dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (Nat.le_of_dvd (SplitInputProjections.modulus_product_pos G) (dvd_mul_left _ _)))

/-- The lower input space has cardinality at most the exponential of T. -/
theorem card_lower_inputs_le_exp_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (LowerInputs G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_lower_inputs_le_pow G (fun i ↦ (i : ℕ) < k))).trans (pow_le_exp_mul_bound hF (by grind))

/-- The upper input space has cardinality at most the exponential of T. -/
theorem card_upper_inputs_le_exp_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (UpperInputs G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_upper_inputs_le_pow G k)).trans (pow_le_exp_mul_bound hF (by grind))

/-- The first upper large side modulus multiplied by the required scale power fits inside the current input modulus. -/
theorem first_large_side_mul_pow_le_input (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (largeSideModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ G.inputModulus k := by
  have hN : G.inputModulus k = G.M (k + 1 + j) * G.u := by grind
  rw [hN, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hF.tower_factor_lower_bound (Nat.cast_nonneg _)

open Nat in
/-- The first upper small side modulus multiplied by the required scale power fits inside the current input modulus. -/
theorem first_small_side_mul_pow_le_input (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (smallSideModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ G.inputModulus k := by
  refine (mul_le_mul_of_nonneg_left hF.tower_factor_lower_bound (cast_nonneg _)).trans ?_
  have h := small_step_capacity G hk
  dsimp only [smallSideModulus, Sum.elim_inr]
  rw [hj, add_zero]
  exact le_trans (le_mul_of_one_le_left (by positivity) (scaled_pi_house_ge_one G)) (by linarith)

theorem dim_div_u_le_tau_quarter (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.tower_carry_error_le_tau
  rw [mul_div_assoc] at h
  nlinarith [show 0 ≤ (Fintype.card w.D : ℝ) / G.u by positivity]

theorem one_div_u_le_tau_quarter (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  (div_le_div_of_nonneg_right (one_le_card_basis_index w) (Nat.cast_nonneg _)).trans (dim_div_u_le_tau_quarter hF)

private theorem house_natCast_ringOfIntegers (m : ℕ) :
    NumberField.house ((m : 𝓞 L) : L) = (m : ℝ) := by
  simpa using NumberField.house_intCast (K := L) (m : ℤ)

open NumberField in
/-- The logarithmic house of the tower stride is bounded by the scale parameter. -/
theorem log_one_add_house_stride_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  rw [house_natCast_ringOfIntegers]
  exact log_one_add_sum_le_add_log hF (Nat.cast_nonneg _) (by exact_mod_cast one_add_stride_le_size_product G (by omega))

open NumberField in
/-- The logarithmic house of each small recursion coefficient, including the terminal adjustment, is bounded by T. -/
theorem log_one_add_house_small_coeff_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  refine (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (house_nonneg _)) ?_).trans (log_one_add_house_stride_le_T hF hk)
  rw [house_natCast_ringOfIntegers, add_le_add_iff_left]
  apply le_trans ?_ (pi_house_le_stride G)
  rcases hc with rfl | rfl <;> split_ifs <;>
    first | simpa using G.pi_house_le_bound k
          | simpa [house, map_zero] using zero_le_one.trans G.one_le_pi_house_bound

open NumberField in
theorem log_one_add_house_zero_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    Real.log (1 + house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  simpa [house, map_zero] using
    (mul_nonneg (by positivity) (Nat.cast_nonneg _)).trans hF.card_le

end ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
end
noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
namespace TriangularResidueChains
open Shukta Shukta.DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

/-- The modular basis coordinates obtained by lifting a vector, multiplying by a ring element and reducing again. -/
def mulResidueCoords t (x : modularBasisCoordinates D m) := reduceBasisCoords b m (t * liftModularBasisVector b x)

variable (n k : ℕ) (a : ℕ → O)

def modularHornerRec (g : ℕ → modularBasisCoordinates D m) : ℕ → modularBasisCoordinates D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + mulResidueCoords b (a (n - (d + 1))) (modularHornerRec g d)
      else g (n - (d + 1))

/-- The modular coordinate at a given level of the backward triangular recursion above a cut. -/
def triangularChain (g : ℕ → modularBasisCoordinates D m) j := modularHornerRec b n k a g (n - j)

private theorem triangular_chain_step (g : ℕ → modularBasisCoordinates D m) {j} (hj : j < n) :
    triangularChain b n k a g j = if k < j then g j + mulResidueCoords b (a j) (triangularChain b n k a g (j + 1)) else g j := by
  conv_lhs => unfold triangularChain; rw [show n - j = n - (j + 1) + 1 by omega, modularHornerRec]
  rw [show n - (n - (j + 1) + 1) = j by omega]
  rfl

/-- The extension of a finite modular coordinate family to natural indices by zero outside its domain. -/
def extendCoordsByZero (g : Fin (n + 1) → modularBasisCoordinates D m) j := if h : j < n + 1 then g ⟨j, h⟩ else 0

def upperTriangularBound (g : Fin (n + 1) → modularBasisCoordinates D m) : Fin (n + 1) → modularBasisCoordinates D m := fun j ↦ triangularChain b n k a (extendCoordsByZero n g) j

theorem upper_triangular_bound_injective : Function.Injective (upperTriangularBound b n k a (m := m)) := by
  intro x y h
  funext ⟨j, hj⟩
  have e := congrFun h ⟨j, hj⟩
  simp only [upperTriangularBound] at e
  by_cases hjn : j < n
  · have h' := congrFun h ⟨j + 1, by omega⟩
    simp only [upperTriangularBound] at h'
    by_cases hk : k < j <;>
      simpa [triangular_chain_step b n k a _ hjn, extendCoordsByZero, hj, hk, h'] using e
  · obtain rfl : j = n := by omega
    simpa [triangularChain, modularHornerRec, extendCoordsByZero, hj] using e

/-- The equivalence on finite modular coordinate families induced by the triangular backward recursion. -/
def triangularChainEquiv [NeZero m] : (Fin (n + 1) → modularBasisCoordinates D m) ≃ (Fin (n + 1) → modularBasisCoordinates D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (upper_triangular_bound_injective b n k a))

open Finset in
/-- Constructs a jointly uniform modular approximation away from the cut with error bounded by the initial and recursive mismatch probabilities. -/
theorem exists_uniform_chain_approx_off_cut [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → DigitSampleSpace → O) {F : DigitSampleSpace → (Fin (n + 1) → modularBasisCoordinates D m)}
    (hF : IsLocallyUniform F) (ε : Fin (n + 1) → ℝ)
    (hFiberMismatchProbBound : ∀ j : Fin (n + 1), uniformEventProb (fun ω ↦ F ω j ≠ reduceBasisCoords b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (hUniformPointwiseBound : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → uniformEventProb (fun ω ↦ H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : DigitSampleSpace → (Fin (n + 1) → modularBasisCoordinates D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω ↦ triangularChainEquiv b n k a (F ω), DigitProbabilityLemmas.locally_uniform_comp_equiv hF _, ?_⟩
  let B := fun (j : Fin (n + 1)) ω ↦ F ω j ≠ reduceBasisCoords b m (ℓ j ω)
  let C := fun j ω ↦ H j ω ≠ ℓ j ω + a j * H (j + 1) ω
  refine DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (B := fun ω ↦ ∃ j ∈ univ, B j ω)
    (C := fun ω ↦ ∃ j ∈ Ioo k n, C j ω)
    ((ShuktaAnalysis.uniformEventProb_exists_le_sum _ _).trans (sum_le_sum fun j _ ↦ hFiberMismatchProbBound j))
    ((ShuktaAnalysis.uniformEventProb_exists_le_sum _ _).trans ((sum_le_sum fun j hj ↦ hchain j (mem_Ioo.1 hj).1 (mem_Ioo.1 hj).2).trans ?_))
    ?_
  · rw [sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    omega
  · intro ω hB hC
    dsimp only [B, C] at hB hC
    push Not at hB hC
    have key (j : ℕ) (hj : j ≤ n) : j ≠ k →
        triangularChain b n k a (extendCoordsByZero n (F ω)) j = reduceBasisCoords b m (H j ω) := by
      induction hj using Nat.decreasingInduction with
      | self =>
        intro hn
        simpa [triangularChain, modularHornerRec, extendCoordsByZero, htop (by omega)] using hB ⟨n, Nat.lt_succ_self _⟩ (mem_univ _)
      | of_succ j hj ih =>
        intro hjk
        have hj' : j < n + 1 := by omega
        rw [triangular_chain_step b n k a _ hj, extendCoordsByZero, dite_eq_left hj', hB ⟨j, hj'⟩ (mem_univ _)]
        split_ifs with hh
        · rw [ih (by omega), hC j (mem_Ioo.2 ⟨hh, hj⟩), reduce_basis_coords_add, mulResidueCoords,
            ModularKernelLifts.ModularCoordinateCongruences.modular_repr_mul_congr b _ (reduce_basis_coords_lift b _)]
        · rw [hUniformPointwiseBound j (by omega)]
    exact fun ⟨j, hj, he⟩ ↦ he (key j (Nat.le_of_lt_succ j.2) hj)

end TriangularResidueChains
end ShuktaAnalysis.Field
end
noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace TowerInputReduction
open TriangularResidueChains
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

def cycleIncidence (terminalModulus : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k ↦ G.inputModulus k) (fun _ ↦ terminalModulus)

instance ne_zero_appended_modulus (terminalModulus : ℕ) [NeZero terminalModulus] (α : Fin G.n ⊕ Fin 1) : NeZero (cycleIncidence G terminalModulus α) := by
  rcases α with k | _
  · exact G.ne_zero_input_modulus k
  simpa

def localPrimeTriple {terminalModulus : ℕ} (T : DigitSampleSpace → modularBasisCoordinates D terminalModulus) (j : ℕ) : DigitSampleSpace → 𝓞 L :=
  if j < G.n then fun ω ↦ liftModularBasisVector b (G.X j ω) else fun ω ↦ liftModularBasisVector b (T ω)

open Sum in
/-- Constructs jointly uniform reductions of the tower inputs and terminal sample with separate mismatch bounds for each modulus. -/
theorem exists_uniform_input_reductions {terminalModulus : ℕ} [NeZero terminalModulus] (T : DigitSampleSpace → modularBasisCoordinates D terminalModulus)
    (hT : IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), T ω)) (m : ℕ) [NeZero m] (hComponentBound : m ≤ G.B₀)
    (hMatrixOrIndexCompatibility : m ≤ terminalModulus) :
    ∃ F : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates D m), IsLocallyUniform F ∧ ∀ j : Fin (G.n + 1),
      uniformEventProb (fun ω ↦ F ω j ≠ reduceBasisCoords b m (localPrimeTriple G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / terminalModulus := by
  let e := (Equiv.sumPiEquivProdPi (fun α ↦ modularBasisCoordinates D (cycleIncidence G terminalModulus α))).trans
    ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) (modularBasisCoordinates D terminalModulus)))
  let X (o) := e.symm ((fun k ↦ G.X k o), T o)
  have hX : IsLocallyUniform X := DigitProbabilityLemmas.locally_uniform_comp_equiv hT e.symm
  have hbase (j) : G.B₀ ≤ G.inputModulus j := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  obtain ⟨F', _, hu, -, he⟩ := locally_uniform_of_interval_shear (fun _ ↦ b) hX (DigitProbability.local_const_variable ()) (DigitProbability.indep_const_of_local hX.1) (by
    rintro (k | _)
    · exact hComponentBound.trans (hbase k)
    · exact hMatrixOrIndexCompatibility)
  have hp (α) : uniformEventProb (fun o ↦ F' α o ≠ reduceBasisCoords b m (liftModularBasisVector b (X o α))) ≤
      Fintype.card D * (m : ℝ) / cycleIncidence G terminalModulus α :=
    (DigitProbability.uniform_event_prob_mono fun o hS heq ↦ hS (by
      rw [heq, reduce_basis_coords_add, reduce_basis_coords_lift, eq_comm, add_eq_left]
      simp [reduce_basis_coords_eq_zero_iff, Ideal.mem_span_singleton, zsmul_eq_mul])).trans (he α)
  refine ⟨fun ω j ↦ F' (finSumFinEquiv.symm j) ω,
    DigitProbabilityLemmas.locally_uniform_comp_equiv (DigitProbabilityLemmas.locally_uniform_comp_equiv hu
      (Equiv.arrowProdEquivProdArrow _ _ _)).joint_uniform_fst (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_)
  · simp only [finSumFinEquiv_symm_last, Fin.val_last, localPrimeTriple, lt_irrefl, ite_false]
    exact hp (inr 0)
  · simp only [finSumFinEquiv_symm_apply_castSucc, Fin.val_castSucc, localPrimeTriple, j.2, ite_true]
    exact (hp (inl j)).trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.tower_base_pos) (Nat.cast_le.2 (hbase j)))

end TowerInputReduction
namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

open Fintype in
/-- The shared hybrid argument: a family equal to the input lifts below the cut and to the lift of the terminal sample `T` at the
top, satisfying the backward chain relation above the cut up to probability `w`, has a jointly uniform modular approximation. -/
theorem exists_uniform_hybrid_approx {q : ℕ} [NeZero q] {T : DigitSampleSpace → modularBasisCoordinates D q}
    (hT : IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), T ω)) (hq : q ≤ G.B₀) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m]
    {H : ℕ → DigitSampleSpace → 𝓞 L} (a : ℕ → 𝓞 L) (w : ℝ) {β : ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β)
    (hβ' : 1 ≤ (card D : ℝ) → G.n * (card D * m / G.B₀) + card D * m / q + G.n * w ≤ β)
    (hlow : ∀ j < k, H j = fun ω ↦ liftModularBasisVector b (G.X j ω)) (htop : k < G.n → H G.n = fun ω ↦ liftModularBasisVector b (T ω))
    (hchain : ∀ j, k < j → j < G.n → uniformEventProb (fun ω ↦ H j ω ≠ liftModularBasisVector b (G.X j ω) + a j * H (j + 1) ω) ≤ w) :
    ∃ E : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords b m (H j ω)) ≤ β := by
  letI := b.index_nonempty
  have hd : (1 : ℝ) ≤ card D := by exact_mod_cast card_pos
  by_cases hm : m ≤ q
  · obtain ⟨F, hF, hε⟩ := TowerInputReduction.exists_uniform_input_reductions G T hT m (hm.trans hq) hm
    have hl j (hj : j < G.n) : TowerInputReduction.localPrimeTriple G T j = fun ω ↦ liftModularBasisVector b (G.X j ω) := ite_eq_left hj
    obtain ⟨E, hE, h⟩ := TriangularResidueChains.exists_uniform_chain_approx_off_cut b G.n k a hk _ H hF _ hε hw
      (fun j hj ↦ (hlow j hj).trans (hl j (by omega)).symm) (fun h ↦ (htop h).trans (ite_eq_right (lt_irrefl _)).symm)
      fun j h1 h2 ↦ hl j h2 ▸ hchain j h1 h2
    exact ⟨E, hE, h.trans (by simpa [Fin.sum_univ_castSucc] using hβ' hd)⟩
  · obtain ⟨E₀, hE₀, -⟩ := exists_uniform_indep_of_local (Fin (G.n + 1) → modularBasisCoordinates D m) (DigitProbability.local_const_variable ())
    refine ⟨E₀, hE₀, (DigitProbability.finite_entropy_formula _).trans ((hβ' hd).trans' ?_)⟩
    have h1 := (Nat.cast_le.2 (not_le.1 hm).le).trans (le_mul_of_one_le_left (by positivity) hd)
    exact ((one_le_div (by exact_mod_cast NeZero.pos q)).2 h1).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- Constructs a jointly uniform modular approximation to the large hybrid family away from one level with an explicit mismatch bound. -/
theorem exists_uniform_large_hybrid_approx {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords b m (G.largeHybrid k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) :=
  G.exists_uniform_hybrid_approx ((DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure (Equiv.prodAssoc _ _ _).symm).joint_uniform_fst) le_rfl hk m (fun _ ↦ ((G.s : ℕ) : 𝓞 L)) (Fintype.card D / G.u) (by positivity) (by positivity)
    (fun _ ↦ sub_nonneg.1 (by ring_nf; positivity)) (fun j hj ↦ ite_eq_left hj)
    (fun h ↦ (ite_eq_right (by omega)).trans (funext (ResidueRecursion.large_at_height_eq_lift_Z G)))
    fun j h1 h2 ↦ by unfold largeHybrid; split_ifs <;> first | omega | exact G.prob_large_step_failure_le h2

end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace OmittedLevelReductions

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

theorem coe_r_modulus_le_base : (G.rModulus : ℝ) ≤ G.B₀ :=
  r_modulus_cast_le_base G

end OmittedLevelReductions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L} {G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant}
  {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

/-- Evaluates a hybrid approximation on the omitted-level index family in all Galois residue coordinates. -/
theorem exists_side_digit_reduction (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) {V : Fin k ⊕ Fin (G.n - k) → DigitSampleSpace → 𝓞 L} {H : ℕ → DigitSampleSpace → 𝓞 L} (hV : ∀ γ, V γ = H (signedRelRank G k γ))
    (hH : ∀ (m : ℕ) [NeZero m], ∃ E : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates w.D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords (w.binaryFormBasisPolynomial 1) m (H j ω)) ≤
        (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.rModulus + ((G.n : ℝ) + 1) / G.u)) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E V := by
  classical
  have hP' := hF.scale_capacity_bound.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, hAuxiliaryUniform, hpr⟩ := hH ((P : ℕ) ^ sc.n)
  have hr (a : Fin k ⊕ Fin (G.n - k)) : signedRelRank G k a ≤ G.n ∧ signedRelRank G k a ≠ k := by
    cases a <;> simp [signedRelRank] <;> omega
  let f a : Fin (G.n + 1) := ⟨signedRelRank G k a, Nat.lt_succ_of_le (hr a).1⟩
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h <;> simp [f, signedRelRank, Fin.ext_iff] at h ⊢ <;> omega
  refine ⟨fun p o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) (galoisResidueHom (w.primePowerResidueHom P hP' sc.n)) (E₀ o (f p.1)) p.2,
    ?_, fun α τ' ↦ ?_⟩
  · convert joint_uniform_galois_residues (w.coordinate_prime_discriminant_coprime P hP') (w.primePowerResidueHom P hP' sc.n) (w.binaryFormBasisPolynomial 1)
      (IsLocallyUniform.of_reindexing (E := fun j o ↦ E₀ o j) hAuxiliaryUniform hf) using 1
  refine le_trans ?_ (hpr.trans ?_)
  · refine DigitProbability.uniform_event_prob_mono (fun o ho ↦ ⟨f α, (hr α).2, fun heq ↦ ho ?_⟩)
    simp only [heq, eval_reduced_basis_coords, galois_residue_hom_apply, hV, ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP']
    rfl
  · rw [Nat.cast_pow]
    have hQ := OmittedLevelReductions.coe_r_modulus_le_base G
    have hQ' : (0 : ℝ) < G.rModulus := Nat.cast_pos.2 (NeZero.pos _)
    let x : ℝ := ((P : ℕ) : ℝ) ^ sc.n
    let u : ℝ := G.n + 1
    let d : ℝ := Fintype.card w.D
    have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hx : 0 ≤ x := by positivity
    have h1 := hF.prime_power_error_le_tau_eighth P hP
    have h2 := hF.tower_carry_error_le_tau
    change d * (2 * u * x / G.B₀ + 2 * x / G.rModulus + u / G.u) ≤ _
    calc _ ≤ d * (2 * u * x / G.rModulus + 2 * u * x / G.rModulus + u / G.u) := by gcongr; nlinarith
      _ ≤ _ := by linear_combination h1 + h2 / 8

/-- Constructs approximate prime power digit reductions of the large side family with error at most one quarter of tau. -/
theorem exists_large_side_digit_reduction (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ ↦ w.liftBasisVariable 1 (largeSideSample G k γ)) :=
  exists_side_digit_reduction hF hk hP (lift_large_side_eq_hybrid G hk) fun m _ ↦ (G.exists_uniform_large_hybrid_approx hk.le m).imp
    fun _ h ↦ ⟨h.1, h.2.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))⟩

/-- Constructs approximate prime power digit reductions of the small side family with error at most one quarter of tau. -/
theorem exists_small_side_digit_reduction (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ ↦ w.liftBasisVariable 1 (smallSideSample G c₀ k γ)) :=
  exists_side_digit_reduction hF hk hP (lift_small_side_eq_hybrid G hc hk) fun m _ ↦ G.exists_uniform_hybrid_approx ((DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodProdProdComm _ _ _ _))).joint_uniform_fst)
    (ResidueTowerBounds.r_modulus_le_base G) hk.le m (fun i ↦ G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) (1 / G.u) (by positivity) (by positivity)
    (fun hd ↦ by obtain ⟨d, hd, e⟩ := le_iff_exists_nonneg_add.1 hd; rw [← e]; exact sub_nonneg.1 (by ring_nf; positivity))
    (fun j hj ↦ ite_eq_left hj) (fun h ↦ (ite_eq_right (by omega)).trans (ite_eq_left rfl))
    fun j h1 h2 ↦ (DigitProbability.fin_prob_congr fun ω ↦ by
      unfold smallHybrid
      split_ifs <;> try omega
      · rw [‹j + 1 = G.n›, ResidueRecursion.small_at_height_eq_top]; simp only [scaledRTop, mul_assoc]
      · rw [mul_one]).trans_le (G.prob_small_step_failure_le hc h2)

end ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

open Finset in
/-- Constructs a sample symmetry realizing the zero terminal recursion and approximately realizing the translated recursion while fixing the remaining tower data. -/
theorem exists_action_realizing_small_residues : ∃ γ : DigitRenamingGroup,
    (∀ k < G.n, renameDigits γ (G.X k) = fun ω ↦ reduceBasisCoords b (G.inputModulus k) (G.small (fun _ ↦ 0) k ω)) ∧ renameDigits γ G.R = G.R ∧
      renameDigits γ G.Z = G.Z ∧ (∀ j < G.N, renameDigits γ (G.rCopies j) = G.rCopies j ∧ renameDigits γ (G.zCopies j) = G.zCopies j) ∧
      ∀ k < G.n, uniformEventProb (fun ω ↦ liftModularBasisVector b (renameDigits γ (fun ω ↦ translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.R ω))) ω) ≠
        G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let A := (k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)
  let Y (ω : DigitSampleSpace) : A := fun k ↦ reduceBasisCoords b _ (G.small (fun _ ↦ 0) k ω)
  let next (t : A) (k : ℕ) :=
    if h : k + 1 < G.n then liftModularBasisVector b (t ⟨k + 1, h⟩) else 0
  let f (t : A) : A := fun k ↦ t k - reduceBasisCoords b (G.inputModulus k) (G.π k * next t k)
  have hf (ω) : f (Y ω) = fun k : Fin G.n ↦ G.X k ω := by
    funext k
    have he : next (Y ω) k = G.small (fun _ ↦ 0) (k + 1) ω := by
      unfold next
      split_ifs with h
      · change liftModularBasisVector b (reduceBasisCoords b _ _) = _
        rw [ResidueRecursion.small_eq_lift_step G _ h ω, reduce_basis_coords_lift]
      · rw [show (k : ℕ) + 1 = G.n by omega, ResidueRecursion.small_at_height_eq_top]
    simp only [f, Y, he, ResidueRecursion.small_eq_lift_step G _ k.2, reduce_basis_coords_lift,
      reduce_basis_coords_add, add_sub_cancel_right]
  have hU := G.unitIntervalMeasure.joint_uniform_fst
  have hs : Function.Surjective f := fun t ↦ (hU.surjective t).elim fun ω h ↦ ⟨Y ω, (hf ω).trans h⟩
  let e := Equiv.ofBijective f hs.bijective_of_finite
  obtain ⟨γ, hγ, hrest⟩ := exists_rename_by_dependent_equiv hU (locally_uniform_pair_iff.1 G.unitIntervalMeasure).2.2 (fun _ ↦ e.symm)
  have hX k (hk : k < G.n) : renameDigits γ (G.X k) = fun ω ↦ reduceBasisCoords b (G.inputModulus k) (G.small (fun _ ↦ 0) k ω) :=
    funext fun ω ↦ congrFun ((congrFun hγ ω).trans (e.symm_apply_eq.2 (hf ω).symm)) ⟨k, hk⟩
  have hR : renameDigits γ G.R = G.R := congrArg (fun f o ↦ (f o).2.1) hrest
  refine ⟨γ, hX, hR, congrArg (fun f o ↦ (f o).1) hrest, fun j hj ↦
    ⟨congrArg (fun f o ↦ ((f o).2.2 ⟨j, hj⟩).1) hrest,
      congrArg (fun f o ↦ ((f o).2.2 ⟨j, hj⟩).2) hrest⟩, fun k hk ↦ ?_⟩
  have hw0 := fun {i} ↦ G.prob_small_step_failure_le (c₀ := 0) (k := i) (Or.inl rfl)
  have hSmallStepWithR := fun {i} ↦ G.prob_small_step_failure_le (c₀ := 1) (k := i) (Or.inr rfl)
  unfold scaledRTop at hw0 hSmallStepWithR
  simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul] at hw0 hSmallStepWithR
  refine (DigitProbability.uniform_event_prob_mono fun ω hω ↦ ?_).trans ((ModularCarryProb.uniformEventProb_exists_le_sum fun (i : Fin G.n) ω ↦
      G.small (fun _ ↦ 0) i ω ≠ _ ∨ G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) i ω ≠ _).trans
    ((sum_le_sum fun (i : Fin G.n) _ ↦ DigitFiltrationStabilizerProjection.event_prob_or_le_add (hw0 i.2) (hSmallStepWithR i.2)).trans ?_))
  · by_contra! hno
    refine hω ?_
    have h := Nat.decreasingInduction' (P := fun j ↦ G.small (fun _ ↦ 0) j ω +
        G.suffixProduct j * liftModularBasisVector b (G.R ω) = G.small (fun o ↦ liftModularBasisVector b (G.R o)) j ω)
      (fun j hj _ ih ↦ by
        obtain ⟨h0, h1⟩ := hno ⟨j, hj⟩
        rw [h0, h1, ← ih, suffixProduct, prod_eq_prod_Ico_succ_bot hj, ← suffixProduct]
        ring) hk.le (by simp [ResidueRecursion.small_at_height_eq_top, suffixProduct])
    change liftModularBasisVector b (translateModularCoords b (renameDigits γ (G.X k) ω)
      (G.suffixProduct k * liftModularBasisVector b (renameDigits γ G.R ω))) = _
    rw [hX k hk, hR, translateModularCoords, ← reduce_basis_coords_add, h, ResidueRecursion.small_eq_lift_step G _ hk ω, reduce_basis_coords_lift]
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf; exact le_rfl

end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

def lam : DigitSampleSpace → 𝓞 L := fun ω ↦ ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * liftModularBasisVector b (G.X k ω)

def top (j : ℕ) : DigitSampleSpace → modularBasisCoordinates D (G.M 0) := fun ω ↦
  reduceBasisCoords b (G.M 0) (lam G ω + G.weightedSuffixSum * liftModularBasisVector b (G.rCopies j ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω))

open Finset in
/-- Expands a large recursive residue modulo its level modulus as a weighted tail sum plus the scaled terminal contribution. -/
theorem reduce_large_rec_eq_weighted_sum ω {k} (hk : k ≤ G.n) :
    let W j := (∑ i ∈ Ico j G.n, (G.s : 𝓞 L) ^ (i - j) * liftModularBasisVector b (G.X i ω)) +
      (G.s : 𝓞 L) ^ (G.n - j) * liftModularBasisVector b (G.Z ω)
    reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω) = reduceBasisCoords b (G.M k) (W k) := by
  intro W
  induction hk using Nat.decreasingInduction with
  | self => simp [W, PrimePowerResidueTower.ResidueRecursion.large_at_height_eq_lift_Z]
  | of_succ i hi ih =>
    have e : reduceBasisCoords b (G.M i) ((G.s : 𝓞 L) * G.has_nontrivial_field_element (i + 1) ω) =
        reduceBasisCoords b (G.M i) ((G.s : 𝓞 L) * W (i + 1)) := by
      rw [reduce_eq_iff_sub_mem, ← mul_sub, PrimePowerResidueTower.ResidueRecursion.level_modulus_eq_stride_mul_next G hi,
        Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((reduce_eq_iff_sub_mem b _).1 ih)
    rw [PrimePowerResidueTower.ResidueRecursion.large_eq_lift_step G hi, reduce_basis_coords_lift,
      reduce_basis_coords_add, e, ← reduce_basis_coords_add]
    congr 1
    dsimp only [W]
    have hp j (hj : i < j) : j - (i + 1) + 1 = j - i := by omega
    rw [sum_eq_sum_Ico_succ_bot hi, mul_add, mul_sum, ← mul_assoc, ← pow_succ', hp _ hi]
    simp only [Nat.sub_self, pow_zero, one_mul, add_assoc]
    congr 2
    exact sum_congr rfl fun j hj ↦ by rw [← mul_assoc, ← pow_succ', hp _ (mem_Ico.1 hj).1]

/-- The initial large residue is the reduced lift of the weighted input sum plus the scaled terminal Z lift. -/
theorem large_zero_eq_lift_lam_add_top (ω : DigitSampleSpace) :
    G.has_nontrivial_field_element 0 ω = liftModularBasisVector b (reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ω))) := by
  rw [show (G.S : 𝓞 L) = (G.s : 𝓞 L) ^ G.n by push_cast; ring]
  simpa only [lam, Finset.range_eq_Ico, Nat.sub_zero, PrimePowerResidueTower.ResidueRecursion.lift_reduce_large_apply G (Nat.zero_le _)] using
    congrArg (liftModularBasisVector b) (reduce_large_rec_eq_weighted_sum G ω (Nat.zero_le G.n))

open DigitProbabilityLemmas in
theorem exists_reindexing_extension {j} (hj : j < G.N) : ∃ g : DigitRenamingGroup,
    (∀ k < G.n, renameDigits g (G.X k) = fun ω ↦ translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ∧ renameDigits g G.Z = G.zCopies j := by
  classical
  have hX := G.unitIntervalMeasure.joint_uniform_fst
  have hI := G.unitIntervalMeasure.indep_generated_of_disjoint_supports
  have ⟨hu, hi⟩ := Indep.shearTransform hX
    (hI.mono (determined_by_refl _) fun _ _ h ↦ congrArg (fun p ↦ p.2.2 ⟨j, hj⟩) h) fun w ↦
    Equiv.addRight (fun k ↦ reduceBasisCoords b (G.inputModulus k) (G.suffixProduct k * liftModularBasisVector b w.1))
  have hz := (IsLocallyUniform.trivialObject G.unitIntervalMeasure.snd.snd.snd ⟨j, hj⟩).snd
  have hV := (DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure (Equiv.prodAssoc _ _ _).symm).joint_uniform_fst
  have hV' := locally_uniform_pair_iff.2 ⟨hu, hz,
    hi.mono (determined_by_refl _) fun _ _ h ↦ congrArg Prod.snd h⟩
  obtain ⟨g, hg, hz⟩ := exists_rename_pair_of_same_law hV.1 hV'.1 (same_law_of_locally_uniform hV hV')
  exact ⟨g, fun k hk ↦ congrArg (fun f o ↦ f o ⟨k, hk⟩) hg, hz⟩

end ShuktaAnalysis.Field.TowerResidueCopies
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

open NumberField in
private theorem house_prod_le_pow_card {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c) k :
    house ((G.suffixProduct k : 𝓞 L) : L) ≤ G.piHouseBound ^ (G.n - k) := by
  rw [PrimePowerResidueTower.suffixProduct]
  push_cast
  rw [house, map_prod, ← Nat.card_Ico, ← Finset.prod_const]
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ G.pi_house_le_bound i)

variable {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

open PrimePowerResidueTower in
/-- Translating an input by its suffix product times a replicated R lift causes wraparound with probability at most the reciprocal of u. -/
theorem prob_suffix_shift_wrap_le {j k} (hj : j < G.N) (hk : k < G.n) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ≠ liftModularBasisVector b (G.X k ω) + G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) ≤
      1 / (G.u : ℝ) := by
  refine G.translate_wrap_prob_le hk ((ResidueRecursion.indep_input_and_rest G hk).mono (DigitProbabilityLemmas.determined_by_refl _)
    fun ω ω' h ↦ congrArg (fun p ↦ liftModularBasisVector b (p.2.2.2 ⟨j, hj⟩).1) h) (house_prod_le_pow_card G k)
    (fun ω ↦ Nat.cast_le.2 (basis_max_coeff_lift_lt_modulus b _).le) ?_
  let m := G.n - k - 1
  have hm : G.n - k = m + 1 := by dsimp [m]; omega
  have e : (G.inputModulus k : ℝ) = G.B₀ * ((G.s : ℝ) ^ m * G.u) := by
    simp only [inputModulus, s, u, Nat.cast_mul, Nat.cast_pow, ← pow_mul]
    ring
  rw [e, hm, pow_succ]
  calc _ = c ^ 4 * G.piHouseBound * G.rModulus * (G.piHouseBound ^ m * G.u) := by ring
    _ ≤ _ := by
      have := zero_le_one.trans G.one_le_pi_house_bound
      have := G.scaled_r_modulus_le_base
      have := pi_house_le_stride G
      gcongr

end ShuktaAnalysis.Field.TowerResidueCopies
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

/-- Constructs bounded representatives of every coprime residue class inside the ideal generated by the weighted suffix sum and tower power. -/
theorem exists_bounded_tower_ideal_reps {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : modularBasisCoordinates D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)} ∧ reduceBasisCoords b N₀ (rep r) = r ∧
      (basisCoeffMaxAbs b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  let 𝔞 : Ideal (𝓞 L) := Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)}
  let 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)}
  have hS : (G.S : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have h0 : 𝔞 * 𝔫 ≠ ⊥ :=
    (𝔞 * 𝔫).ne_bot_iff.2 ⟨_, Ideal.mul_mem_mul hS (Ideal.mem_span_singleton_self _), by simp [G.q₀.2.ne_zero, NeZero.ne N₀]⟩
  have hcN : IsCoprime (N₀ : 𝓞 L) (G.S : 𝓞 L) := by
    simpa using (hN₀.pow_right (2 * G.e * G.n)).isCoprime.map (Int.castRingHom (𝓞 L))
  have hsup : 𝔫 ⊔ 𝔞 = ⊤ := top_unique (((Ideal.isCoprime_span_singleton_iff _ _).2 hcN).sup_eq.ge.trans
    (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem 𝔞).2 hS) _))
  obtain ⟨y, hy, hsize⟩ := G.law.scalar_extension_comparison h0
  refine @Classical.skolem (modularBasisCoordinates D N₀) (fun _ ↦ 𝓞 L)
    (fun r z ↦ z ∈ 𝔞 ∧ reduceBasisCoords b N₀ z = r ∧ (basisCoeffMaxAbs b z : ℝ) ≤ c * A * N₀) |>.1 ?_
  intro r
  obtain ⟨x, hx, v, hv, e⟩ := Submodule.mem_sup.1 (show liftModularBasisVector b r ∈ 𝔫 ⊔ 𝔞 by simp [hsup])
  let q := Ideal.Quotient.mk (𝔞 * 𝔫) v
  have hc := G.law.one_le
  have hq := Ideal.Quotient.eq.1 (hy q)
  refine ⟨y q, (𝔞.sub_mem_iff_left hv).1 (Ideal.mul_le_left hq), ?_, (hsize _).trans ?_⟩
  · refine ((reduce_eq_iff_sub_mem b N₀).2 ?_).trans (reduce_basis_coords_lift b r)
    simpa only [← e, add_comm x v, sub_add_eq_sub_sub] using 𝔫.sub_mem (Ideal.mul_le_right hq) hx
  · rw [mul_assoc, ← Real.pow_rpow_inv_natCast (by positivity : 0 ≤ A * N₀) (@Fintype.card_ne_zero _ _ b.index_nonempty),
      ← one_div, map_mul, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul, Nat.cast_pow, mul_pow]
    gcongr

end ShuktaAnalysis.Field.TowerResidueCopies
end
end
end
