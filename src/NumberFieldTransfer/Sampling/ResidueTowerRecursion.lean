module

public import NumberFieldTransfer.Sampling.RandomizedRadixLifts
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Equivariance.PrimePowerActions
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import DigitFiltration.Probability.SampleSpaces
public import NumberFieldTransfer.Filtrations.LocalShearTransfer

/-! Builds prime-power residue towers and identifies prefix and full probe kernels through mixed-radix coordinates and Frobenius compatibility. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' componentModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero componentModulus] [NeZero q]

private theorem div_block_size_lt_upper_radix a (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  linarith

/-- Equality of two successive quotient digits is equivalent to equality of the combined upper digit. -/
private theorem split_quotients_eq_iff_high_eq a b (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 := NeZero.pos v₁
  have hA := div_block_size_lt_upper_radix a ha
  have hB := div_block_size_lt_upper_radix b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    linarith
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    linarith
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  simp_all

/-- Equality of both upper digit blocks is equivalent to equality of the full upper component of the outer digits. -/
private theorem split_high_eq_iff_outer_fst_eq (x y : modularBasisCoordinates D (m0 * M * v₁ * v')) :
    (optionalClassCode (m0 * M) (lowerFrameTruncation (m0 * M * v₁) x) = optionalClassCode (m0 * M) (lowerFrameTruncation (m0 * M * v₁) y) ∧
      tailDigits (m0 * M * v₁) v' x = tailDigits (m0 * M * v₁) v' y) ↔
      (outerDigits m0 M (v₁ * v') x).1 = (outerDigits m0 M (v₁ * v') y).1 := by
  simp [funext_iff, ← forall_and]
  refine forall_congr' fun j ↦ ?_
  simp only [optionalClassCode, lowerFrameTruncation, ZMod.val_natCast]
  exact split_quotients_eq_iff_high_eq (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem quotient_eq_iff_outer_fst_eq (x y : modularBasisCoordinates D (m0 * M * v₁ * v')) :
    optionalClassCode (m0 * M) x = optionalClassCode (m0 * M) y ↔ (outerDigits m0 M (v₁ * v') x).1 = (outerDigits m0 M (v₁ * v') y).1 := by
  simp [funext_iff, optionalClassCode, outerDigits]
  refine forall_congr' fun j ↦ ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (div_block_size_lt_upper_radix _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (div_block_size_lt_upper_radix _ (ZMod.val_lt (y j)))]

private theorem cast_prefix_val_eq_cast_val (x : modularBasisCoordinates D (m0 * M * v₁ * v')) (j : D) :
    (((lowerFrameTruncation (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [lowerFrameTruncation, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem cast_val_eq_of_lift_sub_mem_span c {q : ℕ} (z w : modularBasisCoordinates D q)
    (h : liftModularBasisVector c z - liftModularBasisVector c w ∈ Ideal.span {(m0 : O)}) j :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← reduce_basis_coords_eq_zero_iff c m0] at h
  have hj := congrFun h j
  simp [reduceBasisCoords, map_sub, Finsupp.coe_sub, basis_repr_lift_modular_vector, Int.cast_sub, Int.cast_natCast, Pi.zero_apply, sub_eq_zero] at hj
  simp_all

private theorem mul_mem_ideal_mul_span_iff {I} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, hLiftWitness⟩
    have hzt : z = t := mul_right_cancel₀ hc (by grind)
    simp_all
  grind

private theorem modular_basis_repr_sub (b : Module.Basis D ℤ O) q s t :
    reduceBasisCoords b q (s - t) = reduceBasisCoords b q s - reduceBasisCoords b q t := by
  simpa only [reduce_basis_coords_hom_apply] using map_sub (reduceBasisCoordsHom b q) s t

private theorem lift_basis_image_eq_equiv_lift b b' (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : modularBasisCoordinates D q) : liftModularBasisVector b' x = σ (liftModularBasisVector b x) := by
  simp_all [liftModularBasisVector]

private theorem nat_mul_mem_span_mul_iff [CharZero O] {N₀} t :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem span_nat_mul_le_span_left {N₀} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by simp⟩

/-- The prefix lift modulo an ideal together with its upper quotient coordinates and the discarded tail digits. -/
def prefixQuotientProbe (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M componentModulus v' : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (lowerFrameTruncation componentModulus x)), optionalClassCode (m0 * M) (lowerFrameTruncation componentModulus x), tailDigits componentModulus v' x)

/-- The full basis lift modulo an ideal paired with the quotient coordinates above the middle block. -/
def fullQuotientProbe (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : modularBasisCoordinates D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b' x), optionalClassCode (m0 * M) x)

section Map
variable {K : Type} [Field K]

/-- The prefix quotient probe modulo a scaled residue kernel induces the same partition as the prime residue and outer digits. -/
theorem ker_prefix_probe_of_residue_map (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') b (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫}
    (hLocalSupportConstraint : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (prefixQuotientProbe b 𝔫 m0 M componentModulus v') =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (ι (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hLocalSupportConstraint
  have key : ∀ x y : modularBasisCoordinates D (m0 * M * v₁ * v'), outerDigits m0 M (v₁ * v') x = outerDigits m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (liftModularBasisVector b (lowerFrameTruncation (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (liftModularBasisVector b (lowerFrameTruncation (m0 * M * v₁) y)) ↔
        ι (liftModularBasisVector b (middleDigits m0 M x)) = ι (liftModularBasisVector b (middleDigits m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, lift_prefix_eq_middle_add_cut_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, lift_prefix_eq_middle_add_cut_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, mul_mem_ideal_mul_span_iff (by grind), RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y ↦ ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp [prefixQuotientProbe, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : outerDigits m0 M (v₁ * v') x = outerDigits m0 M (v₁ * v') y := by
      refine Prod.ext ((split_high_eq_iff_outer_fst_eq x y).1 hct) (funext fun j ↦ ?_)
      have hj := cast_val_eq_of_lift_sub_mem_span b _ _ (Ideal.mul_le_right (Ideal.Quotient.eq.1 hc)) j
      rw [cast_prefix_val_eq_cast_val, cast_prefix_val_eq_cast_val] at hj
      simpa
    simp_all
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (split_high_eq_iff_outer_fst_eq x y).2 (congrArg Prod.fst hr)⟩

/-- Frobenius compatibility identifies the kernel of the twisted full quotient probe with the prime residue and outer digit kernel. -/
theorem ker_full_probe_of_frobenius (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫}
    (hLocalSupportConstraint : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (fullQuotientProbe b' 𝔫 m0 M) =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (ι (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hLocalSupportConstraint
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : modularBasisCoordinates D (m0 * M * v₁ * v'), outerDigits m0 M (v₁ * v') x = outerDigits m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (liftModularBasisVector b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (liftModularBasisVector b' y) ↔
        ι (liftModularBasisVector b (middleDigits m0 M x)) = ι (liftModularBasisVector b (middleDigits m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, lift_basis_image_eq_equiv_lift b b' σ hb' x, lift_basis_image_eq_equiv_lift b b' σ hb' y, ← map_sub, lift_eq_mul_middle_add_outer_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      lift_eq_mul_middle_add_outer_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      mul_mem_ideal_mul_span_iff (by grind), RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y ↦ ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp [fullQuotientProbe, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr :=
      Prod.ext ((quotient_eq_iff_outer_fst_eq x y).1 hcell)
        (funext fun j ↦ cast_val_eq_of_lift_sub_mem_span b' x y (Ideal.mul_le_right (Ideal.Quotient.eq.1 hc)) j)
    simp_all
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (quotient_eq_iff_outer_fst_eq x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

/-- The prefix quotient probe for a principal modulus induces the partition determined by the reduced middle digits and outer digits. -/
theorem ker_prefix_probe_of_principal (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') b {N₀} (hN : N₀ ∣ M) {𝔫}
    (hLocalSupportConstraint : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (prefixQuotientProbe b 𝔫 m0 M componentModulus v') =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hLocalSupportConstraint
  have key : ∀ x y : modularBasisCoordinates D (m0 * M * v₁ * v'), outerDigits m0 M (v₁ * v') x = outerDigits m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (liftModularBasisVector b (lowerFrameTruncation (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (liftModularBasisVector b (lowerFrameTruncation (m0 * M * v₁) y)) ↔
        reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M x)) = reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, lift_prefix_eq_middle_add_cut_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, lift_prefix_eq_middle_add_cut_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, nat_mul_mem_span_mul_iff, ← reduce_basis_coords_eq_zero_iff b N₀, modular_basis_repr_sub, sub_eq_zero]
  refine Setoid.ext fun x y ↦ ?_
  simp [prefixQuotientProbe]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : outerDigits m0 M (v₁ * v') x = outerDigits m0 M (v₁ * v') y := by
      refine Prod.ext ((split_high_eq_iff_outer_fst_eq x y).1 hct) (funext fun j ↦ ?_)
      have hj := cast_val_eq_of_lift_sub_mem_span b _ _ (span_nat_mul_le_span_left (Ideal.Quotient.eq.1 hc)) j
      rw [cast_prefix_val_eq_cast_val, cast_prefix_val_eq_cast_val] at hj
      simpa
    simp_all
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (split_high_eq_iff_outer_fst_eq x y).2 (congrArg Prod.fst hr)⟩

/-- The twisted full quotient probe for a principal ideal has the same kernel as the middle residue and outer digit probe. -/
theorem ker_full_probe_of_principal (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀}
    (hN : N₀ ∣ M) {𝔫} (hLocalSupportConstraint : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (fullQuotientProbe b' 𝔫 m0 M) =
      Setoid.ker (fun x : modularBasisCoordinates D q ↦ (reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M x)), outerDigits m0 M (v₁ * v') x)) := by
  have equiv_mem_nat_span_iff (N₀ : ℕ) t : σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨σ.symm c, σ.injective ?_⟩
      simp_all
    · rintro ⟨c, rfl⟩
      simp
  subst hA
  subst hq
  subst hLocalSupportConstraint
  have key : ∀ x y : modularBasisCoordinates D (m0 * M * v₁ * v'), outerDigits m0 M (v₁ * v') x = outerDigits m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (liftModularBasisVector b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (liftModularBasisVector b' y) ↔
        reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M x)) = reduceBasisCoords b N₀ (liftModularBasisVector b (middleDigits m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, lift_basis_image_eq_equiv_lift b b' σ hb' x, lift_basis_image_eq_equiv_lift b b' σ hb' y, ← map_sub, lift_eq_mul_middle_add_outer_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      lift_eq_mul_middle_add_outer_shift (componentModulus := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, nat_mul_mem_span_mul_iff,
      equiv_mem_nat_span_iff, ← reduce_basis_coords_eq_zero_iff b N₀, modular_basis_repr_sub, sub_eq_zero]
  refine Setoid.ext fun x y ↦ ?_
  simp [fullQuotientProbe]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr :=
      Prod.ext ((quotient_eq_iff_outer_fst_eq x y).1 hcell)
        (funext fun j ↦ cast_val_eq_of_lift_sub_mem_span b' x y (span_nat_mul_le_span_left (Ideal.Quotient.eq.1 hc)) j)
    simp_all
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (quotient_eq_iff_outer_fst_eq x y).2 (congrArg Prod.fst hr)⟩

end Principal

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
open Shukta DigitFiltrations ShuktaAnalysis.Field

/-- The integral lift is the prefix lift plus the prefix modulus times the tail lift. -/
theorem lift_eq_prefix_add_mul_tail {O} [CommRing O] {D : Type} [Fintype D] {componentModulus v' q : ℕ} [NeZero componentModulus] [NeZero v']
    [NeZero q] (hq : q = componentModulus * v') b (x : modularBasisCoordinates D q) :
    liftModularBasisVector b x = liftModularBasisVector b (lowerFrameTruncation componentModulus x) + (componentModulus : O) * liftModularBasisVector b (tailDigits componentModulus v' x) := by
  classical
  simp only [liftModularBasisVector, lowerFrameTruncation, tailDigits, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero componentModulus)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _))]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % componentModulus : ℕ) : O) + (componentModulus : O) * (((x c).val / componentModulus : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  grind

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

def trivialObject {M} M₀ (p : ZMod M × ZMod M₀) :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M} M₀ (p : modularBasisCoordinates D M × modularBasisCoordinates D M₀) : modularBasisCoordinates D M₀ :=
  fun j ↦ trivialObject M₀ (p.1 j, p.2 j)

def idealNormFiberEquiv {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) c :
    {p : ZMod M × ZMod M₀ // trivialObject M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [trivialObject, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [trivialObject, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [trivialObject] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

/-- The equivalence between a fiber of coordinatewise truncation and the product of its individual coordinate fibers. -/
def mapFiberEquivPi {D : Type} {M M₀} (c : modularBasisCoordinates D M₀) :
    {p : modularBasisCoordinates D M × modularBasisCoordinates D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // trivialObject M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j ↦ (f j).1.1, fun j ↦ (f j).1.2), funext fun j ↦ (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

/-- The coordinatewise truncation map has equally sized fibers when the target modulus is no larger than the source modulus. -/
theorem balanced_truncation_map {D} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    HasEqualFiberSizes (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (mapFiberEquivPi c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ ↦ Fintype.card_congr (idealNormFiberEquiv h (c j))]
  simp

theorem card_filter_val_ge_eq_sub {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M ↦ M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) ↦ (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z ↦ (z : ℕ) < M₀)
  simp at h2
  show (Finset.univ.filter fun z : Fin (n + 1) ↦ M₀ ≤ (z : ℕ)).card = _
  omega

theorem card_val_ge_with_decidable_pred {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M ↦ M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M ↦ M₀ ≤ z.val).card = M - M₀ := by
  convert card_filter_val_ge_eq_sub h

end ModulusTruncation

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Couples a uniform modular sample to a uniform sample of smaller modulus with a dimension dependent lift mismatch bound. -/
theorem exists_uniform_smaller_modulus_coupling (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : DigitSampleSpace → modularBasisCoordinates D M)
    (hX : IsLocallyUniform X) :
    ∃ X' : DigitSampleSpace → modularBasisCoordinates D M₀, IsLocallyUniform X' ∧
      uniformEventProb (fun o ↦ liftModularBasisVector b (X o) ≠ liftModularBasisVector b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := exists_uniform_indep_of_local (modularBasisCoordinates D M₀) hX.1
  refine ⟨fun o ↦ ModulusTruncation.map M₀ (X o, Y o), (IsLocallyUniform.comp (locally_uniform_pair_iff.2 ⟨hX, hY, hYX.symm⟩) (ModulusTruncation.balanced_truncation_map h)), ?_⟩
  have hPiCoordMap : ∀ j, uniformEventProb (fun o ↦ M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have hCoordinateUniformOrCase : IsLocallyUniform (fun o ↦ X o j) :=
      IsLocallyUniform.comp hX (equal_fiber_sizes_of_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : D ↦ ZMod M) j) fun z ↦ ⟨fun _ ↦ z, rfl⟩)
    rw [DigitProbability.eventProb_uniform_eq_indicator_average hCoordinateUniformOrCase (fun z : ZMod M ↦ M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp 
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, ModulusTruncation.card_val_ge_with_decidable_pred h, Nat.cast_sub h]
    grind
  calc uniformEventProb (fun o ↦ liftModularBasisVector b (X o) ≠ liftModularBasisVector b (ModulusTruncation.map M₀ (X o, Y o)))
      ≤ uniformEventProb (fun o ↦ ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := DigitProbability.uniform_event_prob_mono (by
    intro o hSideCondition
    by_contra hPointwiseSquaredBound
    push_neg at hPointwiseSquaredBound
    apply hSideCondition
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hPointwiseSquaredBound j (Finset.mem_univ j)
    simp only [ModulusTruncation.map, ModulusTruncation.trivialObject, if_pos hj, ZMod.val_cast_of_lt hj])
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), uniformEventProb (fun o ↦ M₀ ≤ (X o j).val) := by
        unfold uniformEventProb
        have hScaledSetEquality : {ω : DigitSampleSpace | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          aesop
        rw [hScaledSetEquality]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [hPiCoordMap, Finset.sum_const, Finset.card_univ]
        ring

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

structure IsAdmissiblePartitionPair (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (p₀ : LiftedFiltration L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  scale_capacity_bound : w.HasAccurateFieldWindow c sc g
  place_prime_eq_tower_prime : p₀.1.P = G.q₀
  twisted_pi_reduces_to_zero : ∀ k < G.n, p₀.1.ι (stepAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  base_prime_le_T : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  tower_height_le_depth_succ : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  tower_factor_lower_bound : sc.T ^ c ≤ (G.u : ℝ)
  tower_carry_error_le_tau : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  prime_power_error_le_tau_eighth : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) ≤ sc.τ / 8
  r_modulus_lower_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.rModulus : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ sc.T
  lift_error_pos : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  total_lift_error_le_scale : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  one_le_lift_capacity : 1 ≤ G₀
  log_lift_ratio_le_T : Real.log (G₀ / e₀) ≤ sc.T
  lift_capacity_le_scale : 50 * w.fieldConstant * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  two_stage_error_le_scale : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  two_stage_capacity_le_scale : (50 * w.fieldConstant * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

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

theorem mixed_radix_zmod_injective (s m : ℕ) [NeZero s] [NeZero m] :
    Function.Injective fun p : ZMod s × ZMod m ↦ ((p.1.val + s * p.2.val : ℕ) : ZMod (s * m)) := by
  rintro ⟨a, z⟩ ⟨a', z'⟩ h
  have ha := ZMod.val_lt a
  have ha' := ZMod.val_lt a'
  have hz := ZMod.val_lt z
  have hz' := ZMod.val_lt z'
  have hlt' : a'.val + s * z'.val < s * m := by nlinarith
  have h0 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt hlt'] at h0
  have h2 : z.val = z'.val := by
    nlinarith
  exact Prod.ext (ZMod.val_injective _ (by
    have := congrArg (· % s) h0
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    simp_all)) (ZMod.val_injective _ h2)

/-- The mixed radix equivalence sending two residues to their combined residue modulo the product. -/
def combineZModDigitsEquiv (s m : ℕ) [NeZero s] [NeZero m] : ZMod s × ZMod m ≃ ZMod (s * m) :=
  Equiv.ofBijective (fun p ↦ ((p.1.val + s * p.2.val : ℕ) : ZMod (s * m)))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨mixed_radix_zmod_injective s m, by simp⟩)

/-- Rewrites a modular sum using its low digit and the carry into the high digit. -/
theorem cast_add_mul_eq_mod_add_carry s m m' x t (hm : s * m = m') :
    ((x + s * t : ℕ) : ZMod m') = ((x % s + s * ((t + x / s) % m) : ℕ) : ZMod m') := by
  have e1 : x + s * t = x % s + s * ((t + x / s) % m) + s * m * ((t + x / s) / m) := by
    have h1 := Nat.mod_add_div x s
    have h2 := Nat.mod_add_div (t + x / s) m
    nlinarith
  simp_all

variable {D : Type}

/-- The coordinatewise mixed radix equivalence combining two modular basis vectors into one vector of product modulus. -/
def combineBasisDigitsEquiv (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') : modularBasisCoordinates D s × modularBasisCoordinates D m ≃ modularBasisCoordinates D m' where
  toFun p j := ZMod.ringEquivCongr hm (combineZModDigitsEquiv s m (p.1 j, p.2 j))
  invFun x := (fun j ↦ ((combineZModDigitsEquiv s m).symm ((ZMod.ringEquivCongr hm).symm (x j))).1,
    fun j ↦ ((combineZModDigitsEquiv s m).symm ((ZMod.ringEquivCongr hm).symm (x j))).2)
  left_inv p := by
    simp
  right_inv x := by
    simp

theorem combine_basis_digits_equiv_apply (s m m' : ℕ) [NeZero s] [NeZero m] hm p
    (j : D) : combineBasisDigitsEquiv s m m' hm p j = (((p.1 j).val + s * (p.2 j).val : ℕ) : ZMod m') := by
  have combine_zmod_digits_equiv_apply [NeZero s] [NeZero m] (p : ZMod s × ZMod m) : combineZModDigitsEquiv s m p = ((p.1.val + s * p.2.val : ℕ) : ZMod (s * m)) := 
    rfl
  show ZMod.ringEquivCongr hm (combineZModDigitsEquiv s m (p.1 j, p.2 j)) = _
  rw [combine_zmod_digits_equiv_apply, map_natCast]

end MixedRadixCoordinates
end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
namespace ResidueRecursion
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem basis_repr_nat_mul (s : ℕ) t j : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem liftModularBasisVector_modCoord_eq {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    liftModularBasisVector b (reduceBasisCoords b q t) = t := by
  apply b.repr.injective
  ext j
  rw [basis_repr_lift_modular_vector b]
  simp only [reduceBasisCoords]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem reduce_lift_coordinate_eq_cast {q m : ℕ} (x : modularBasisCoordinates D q) j :
    reduceBasisCoords b m (liftModularBasisVector b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp [reduceBasisCoords]
  rw [basis_repr_lift_modular_vector b, Int.cast_natCast]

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

theorem input_modulus_eq_stride_mul_next {k} (hk : k + 1 < G.n) : G.inputModulus k = G.s * G.inputModulus (k + 1) := by
  simp [inputModulus]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem stride_eq_u_mul_u : G.s = G.u * G.u := by
  ring

theorem tower_u_dvd_level_modulus k : G.u ∣ G.M k := Dvd.dvd.mul_left G.prime_power_dvd_base _

theorem stride_dvd_input_modulus k : G.s ∣ G.inputModulus k := by
  rw [input_modulus_eq_u_mul_next G k, stride_eq_u_mul_u G]
  exact mul_dvd_mul_left _ (tower_u_dvd_level_modulus G _)

theorem tower_u_pos : 0 < G.u := pow_pos G.q₀.2.pos _

/-- Every integral basis coordinate of a large residue lies in the canonical interval for its level modulus. -/
theorem large_repr_nonneg_lt_modulus {k} (hk : k ≤ G.n) ω j :
    0 ≤ b.repr (G.has_nontrivial_field_element k ω) j ∧ b.repr (G.has_nontrivial_field_element k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [large_eq_lift_step G h ω, basis_repr_lift_modular_vector b]
    grind
  · have hk' := le_antisymm hk h
    subst hk'
    rw [large_at_height_eq_lift_Z G ω, basis_repr_lift_modular_vector b, level_modulus_at_height_eq_base G]
    grind

theorem lift_reduce_large_apply {k} (hk : k ≤ G.n) ω : liftModularBasisVector b (reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω)) = G.has_nontrivial_field_element k ω :=
  liftModularBasisVector_modCoord_eq fun j ↦ large_repr_nonneg_lt_modulus G hk ω j

theorem large_repr_eq_val_reduce {k} (hk : k ≤ G.n) ω j :
    b.repr (G.has_nontrivial_field_element k ω) j = ((reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω) j).val : ℤ) := by
  conv_lhs => rw [← lift_reduce_large_apply G hk ω]
  rw [basis_repr_lift_modular_vector b]


/-- The large recursion agrees on samples with identical relevant tail coordinates and terminal Z values. -/
theorem large_rec_congr_of_tail_eq {j} (hj : j ≤ G.n) {ω ω'}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (integerNodeProjectiveConv : G.Z ω = G.Z ω') :
    G.largeResidueRec j ω = G.largeResidueRec j ω' := by
  induction j with
  | zero => grind [largeResidueRec]
  | succ j ih =>
    grind [largeResidueRec]

/-- The small recursion agrees on samples with identical relevant tail coordinates and terminal values. -/
theorem small_rec_congr_of_tail_eq (top : DigitSampleSpace → 𝓞 L) {j} (hj : j ≤ G.n) {ω ω'}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.smallResidueRec top j ω = G.smallResidueRec top j ω' := by
  induction j with
  | zero => simpa
  | succ j ih =>
    grind [smallResidueRec]

/-- Each large recursive residue depends only on the remaining input coordinates and the terminal Z sample. -/
theorem large_factors_through_tail_Z {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.has_nontrivial_field_element k) (fun ω ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX :=
    fun j ↦ congrFun (congrArg Prod.fst h) j
  exact large_rec_congr_of_tail_eq G (by omega) (fun i hi hi' ↦ hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

/-- Each small recursive residue with scaled R terminal value depends only on the remaining coordinates and R. -/
theorem small_factors_through_tail_R c₀ {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.small (G.scaledRTop c₀) k) (fun ω ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX :=
    fun j ↦ congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine small_rec_congr_of_tail_eq G _ (by omega) (fun i hi hi' ↦ hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [scaledRTop, hR]

def eraseSelectedCoordinates {k} hk :=
  fun ω : DigitSampleSpace ↦ ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} ↦ G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω))

/-- The selected input and the tuple of all remaining tower samples are jointly uniform. -/
theorem uniform_input_and_rest {k} (hk : k < G.n) : IsLocallyUniform (commonRefinement (G.X k) (eraseSelectedCoordinates G hk)) := DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n ↦
      modularBasisCoordinates D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

theorem uniform_tower_input {k} (hk : k < G.n) : IsLocallyUniform (G.X k) := (locally_uniform_pair_iff.1 (uniform_input_and_rest G hk)).1

theorem indep_input_and_rest {k} (hk : k < G.n) : Indep (G.X k) (eraseSelectedCoordinates G hk) :=
  (locally_uniform_pair_iff.1 (uniform_input_and_rest G hk)).2.2

theorem uniform_tower_Z : IsLocallyUniform G.Z :=
  DigitProbabilityLemmas.locally_uniform_fst_of_pair (locally_uniform_pair_iff.1 G.unitIntervalMeasure).2.1


theorem residue_comparison_bound {Γ Δ Θ : Type} {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} {C : DigitSampleSpace → Θ} (h : IsDeterminedBy A B) (h' : IsDeterminedBy B C) :
    IsDeterminedBy A C :=
  by grind [IsDeterminedBy]

theorem tail_with_Z_factors_through_rest {k} (hk : k < G.n) :
    IsDeterminedBy (fun ω ↦ ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} ↦ G.X j ω), G.Z ω)) (eraseSelectedCoordinates G hk) := by
  intro ω ω' h
  simp [eraseSelectedCoordinates] at h
  obtain ⟨hX, integerNodeProjectiveConv, -, -⟩ := h
  refine Prod.ext (funext fun j ↦ ?_) integerNodeProjectiveConv
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e ↦ by simp_all⟩

theorem tail_with_R_factors_through_rest {k} (hk : k < G.n) :
    IsDeterminedBy (fun ω ↦ ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} ↦ G.X j ω), G.R ω)) (eraseSelectedCoordinates G hk) := by
  intro ω ω' h
  simp [eraseSelectedCoordinates] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j ↦ ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e ↦ by simp_all⟩

/-- The input at a level is independent of the modular coordinates of the next large residue. -/
theorem indep_input_large_succ_coords {k} (hk : k < G.n) :
    Indep (G.X k) (fun ω ↦ reduceBasisCoords b (G.M (k + 1)) (G.has_nontrivial_field_element (k + 1) ω)) :=
  (indep_input_and_rest G hk).mono (DigitProbabilityLemmas.determined_by_refl _)
    (residue_comparison_bound (DigitProbabilityLemmas.determined_by_of_comp (G.has_nontrivial_field_element (k + 1)) (reduceBasisCoords b (G.M (k + 1))))
      (residue_comparison_bound (large_factors_through_tail_Z G (by omega)) (tail_with_Z_factors_through_rest G hk)))

/-- The input at a level is independent of the next small recursive residue. -/
theorem indep_input_small_succ c₀ {k} (hk : k < G.n) : Indep (G.X k) (G.small (G.scaledRTop c₀) (k + 1)) :=
  (indep_input_and_rest G hk).mono (DigitProbabilityLemmas.determined_by_refl _)
    (residue_comparison_bound (small_factors_through_tail_R G c₀ (by omega)) (tail_with_R_factors_through_rest G hk))

end ResidueRecursion
end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

namespace MixedRadixCoordinates

/-- Expresses a modular integer sum as the mixed radix combination of its low digit and translated high digit. -/
theorem cast_int_add_mul_eq_digits_with_carry (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) y :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    simp
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← cast_add_mul_eq_mod_add_carry s m m' x y.val hm]
  simp

end MixedRadixCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- Establishes uniformity of the large residue coordinates by induction on the remaining tower depth. -/
theorem uniform_large_coords_by_depth : ∀ d k, G.n - k = d → k ≤ G.n → IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM := (ResidueRecursion.level_modulus_at_height_eq_base G).symm
    convert (DigitProbabilityLemmas.locally_uniform_comp_equiv (ResidueRecursion.uniform_tower_Z G)
      (Equiv.piCongrRight fun _ : D ↦ (ZMod.ringEquivCongr hM).toEquiv)) using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [ResidueRecursion.large_at_height_eq_lift_Z G ω, ResidueRecursion.reduce_lift_coordinate_eq_cast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by grind)]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have hIndexBound : k < G.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := (ResidueRecursion.level_modulus_eq_stride_mul_next G hIndexBound).symm
    have hSubgradBound := Indep.shearTransform hY (ResidueRecursion.indep_input_large_succ_coords G hIndexBound).symm
      (fun x ↦ Equiv.addRight (fun j ↦ (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := ResidueRecursion.stride_dvd_input_modulus G k
    have hLowDigitIndepShiftedHigh := hSubgradBound.2.symm.mono
      (DigitProbabilityLemmas.determined_by_of_comp (G.X k) fun x ↦ fun j ↦ (((x j).val : ℕ) : ZMod G.s))
      (DigitProbabilityLemmas.determined_by_refl _)
    have hP := locally_uniform_pair_iff.2 ⟨(by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j ↦ ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        aesop
      have h := IsLocallyUniform.comp (ResidueRecursion.uniform_tower_input G hIndexBound) (equal_fiber_sizes_of_surjective_add_hom _ hf)
      simpa), hSubgradBound.1, hLowDigitIndepShiftedHigh⟩
    convert (DigitProbabilityLemmas.locally_uniform_comp_equiv hP (MixedRadixCoordinates.combineBasisDigitsEquiv (D := D) G.s (G.M (k + 1)) (G.M k) hMk)) using 1
    funext ω
    funext j
    rw [MixedRadixCoordinates.combine_basis_digits_equiv_apply, ResidueRecursion.large_eq_lift_step G hIndexBound ω, reduce_basis_coords_lift b,
      show ∀ t, reduceBasisCoords b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ ↦ rfl,
      map_add, Finsupp.add_apply, basis_repr_lift_modular_vector b, ResidueRecursion.basis_repr_nat_mul,
      ResidueRecursion.large_repr_eq_val_reduce G (by omega : k + 1 ≤ G.n)]
    exact MixedRadixCoordinates.cast_int_add_mul_eq_digits_with_carry G.s (G.M (k + 1)) (G.M k) hMk _ _

/-- The large recursive residue at each valid tower level has uniform modular coordinates. -/
theorem uniform_large_coords {k} (hk : k ≤ G.n) : IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω)) :=
  G.uniform_large_coords_by_depth _ k rfl hk

theorem lift_reduce_large_eq {k} (hk : k ≤ G.n) : (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.M k) (G.has_nontrivial_field_element k ω))) = G.has_nontrivial_field_element k := by
  funext ω
  exact ResidueRecursion.lift_reduce_large_apply G hk ω

theorem large_factors_through_tail_Z {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.has_nontrivial_field_element k) (fun ω ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j ω), G.Z ω)) :=
  ResidueRecursion.large_factors_through_tail_Z G hk

/-- The probability that a large recursive step undergoes modular wraparound is at most the basis dimension divided by u. -/
theorem prob_large_step_failure_le {k : ℕ} (hk : k < G.n) :
    uniformEventProb (fun ω ↦ G.has_nontrivial_field_element k ω ≠ liftModularBasisVector b (G.X k ω) + (G.s : 𝓞 L) * G.has_nontrivial_field_element (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have hu : (G.u : ℝ) ≠ 0 := by exact_mod_cast (ResidueRecursion.tower_u_pos G).ne'
  refine (DigitProbability.fin_prob_congr fun ω ↦ ?_).trans_le ((ModularKernelLifts.scaled_lift_wrap_prob_le b (X₁ := G.X k) (T := fun _ ↦ 0)
    (ResidueRecursion.level_modulus_eq_stride_mul_next G hk) (ResidueRecursion.stride_dvd_input_modulus G k) (G.uniform_large_coords (k := k + 1) hk)
    ((ResidueRecursion.indep_input_large_succ_coords G hk).symm.mono (DigitProbabilityLemmas.determined_by_refl _) fun _ _ h ↦ by rw [h])).trans_eq ?_)
  · rw [translateModularCoords, reduce_basis_coords_zero, add_zero, ResidueRecursion.lift_reduce_large_apply G hk, ← ResidueRecursion.large_eq_lift_step G hk]
  · rw [div_eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne _)) hu, ResidueRecursion.input_modulus_eq_u_mul_next, ResidueRecursion.level_modulus_eq_stride_mul_next G hk,
      ResidueRecursion.stride_eq_u_mul_u]
    push_cast
    ring

/-- The small residue coordinates are uniform when the terminal multiplier is zero or one. -/
theorem uniform_small_coords {c₀} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) :
    IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.inputModulus k) (G.small (G.scaledRTop c₀) k ω)) := by
  convert ((Indep.shearTransform (ResidueRecursion.uniform_tower_input G hk) (ResidueRecursion.indep_input_small_succ G c₀ hk)
    fun y : 𝓞 L ↦ Equiv.addRight (reduceBasisCoords b (G.inputModulus k) (G.π k * y))).1) using 1
  funext ω
  rw [ResidueRecursion.small_eq_lift_step G _ hk ω, reduce_basis_coords_lift b, reduce_basis_coords_add b, reduce_basis_coords_lift b]
  rfl

theorem lift_reduce_small_eq {c₀} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) :
    (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.inputModulus k) (G.small (G.scaledRTop c₀) k ω))) = G.small (G.scaledRTop c₀) k := by
  funext ω
  rw [ResidueRecursion.small_eq_lift_step G _ hk ω, reduce_basis_coords_lift b]

theorem small_factors_through_tail_R c₀ {k} (hk : k ≤ G.n) :
    IsDeterminedBy (G.small (G.scaledRTop c₀) k) (fun ω ↦ ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} ↦ G.X j ω), G.R ω)) :=
  ResidueRecursion.small_factors_through_tail_R G c₀ hk

/-- The probability that the small recursion differs from its unreduced step is at most the reciprocal of u. -/
theorem prob_small_step_failure_le {c₀} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) :
    uniformEventProb (fun ω ↦ G.small (G.scaledRTop c₀) k ω ≠ liftModularBasisVector b (G.X k ω) + G.π k * G.small (G.scaledRTop c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind :=
    (ResidueRecursion.indep_input_small_succ G c₀ hk).mono (DigitProbabilityLemmas.determined_by_refl _)
      (DigitProbabilityLemmas.determined_by_of_comp (G.small (G.scaledRTop c₀) (k + 1)) fun y ↦ G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast ResidueRecursion.tower_u_pos G
  have hc1 := G.law.one_le
  have hH := G.one_le_pi_house_bound
  obtain ⟨side, hStageModulusControl, hSideScaledLeInputModulus⟩ : ∃ side : ℕ, (∀ ω, basisCoeffMaxAbs b (G.small (G.scaledRTop c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.piHouseBound * side * G.u ≤ G.inputModulus k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | hDepthLeOutside
    · refine ⟨G.inputModulus (k + 1), fun ω ↦ ?_, ?_⟩
      · rw [ResidueRecursion.small_eq_lift_step G _ hlt ω]
        exact (basis_max_coeff_lift_lt_modulus b _).le
      · have e : (G.inputModulus k : ℝ) = (G.u : ℝ) * ((G.inputModulus (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [ResidueRecursion.input_modulus_eq_stride_mul_next G hlt, ResidueRecursion.stride_eq_u_mul_u G]
          grind
        rw [e]
        calc c ^ 4 * G.piHouseBound * (G.inputModulus (k + 1) : ℝ) * G.u = c ^ 4 * G.piHouseBound * ((G.inputModulus (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.inputModulus (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u (by positivity)
    · have hIndexBound : k + 1 = G.n := by omega
      refine ⟨G.rModulus, fun ω ↦ ?_, ?_⟩
      · rw [hIndexBound, ResidueRecursion.small_at_height_eq_top    G]
        rcases hc with rfl | rfl
        · simp [scaledRTop, basisCoeffMaxAbs]
        · simp [scaledRTop, one_mul]
          exact (basis_max_coeff_lift_lt_modulus b _).le
      · have e : (G.inputModulus k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          grind
        rw [e]
        exact mul_le_mul_of_nonneg_right G.scaled_r_modulus_le_base hu.le
  have hB : ∀ ω, basisCoeffMaxAbs b (G.π k * G.small (G.scaledRTop c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.piHouseBound * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (basisCoeffMaxAbs b (G.π k * G.small (G.scaledRTop c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * basisCoeffMaxAbs b (G.small (G.scaledRTop c₀) (k + 1) ω) :=
          G.law.basis_max_coeff_mul_le _ _
      _ ≤ c ^ 3 * G.piHouseBound * side := by
          have h1 : (basisCoeffMaxAbs b (G.small (G.scaledRTop c₀) (k + 1) ω) : ℝ) ≤ side := by simp_all
          have h2 := G.pi_house_le_bound k
          bound
  have h := prob_lift_translate_ne_add_le b (ResidueRecursion.uniform_tower_input G hk) hind hB
  refine (DigitProbabilityLemmas.fin_prob_congr fun ω ↦ ?_).trans_le (h.trans ?_)
  · rw [ResidueRecursion.small_eq_lift_step G _ hk ω, reduce_basis_coords_add b, reduce_basis_coords_lift b]
    rfl
  · have hcard := G.law.card_le
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.piHouseBound * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.piHouseBound * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard (Nat.floor_le (by positivity)) (by   positivity) (by linarith)
      _ ≤ G.inputModulus k := by linarith
      _ = 1 * G.inputModulus k := by ring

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

/-- The additive projection onto the selected input and the lower and upper tuples is surjective. -/
theorem split_projection_surjective k hk : Function.Surjective (proj G k hk) := by
  rintro ⟨x, hObjectiveNonneg, f1, z, r⟩
  refine ⟨(Function.update (fun i ↦ if h : (i : ℕ) < k then hObjectiveNonneg ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · grind
  grind

theorem uniform_tower_input {a} (ha : a < G.n) : IsLocallyUniform (G.X a) := by
  let f : TowerInputTuple G →+ modularBasisCoordinates D (G.inputModulus a) :=
    { toFun := fun t ↦ t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine G.unitIntervalMeasure.comp (equal_fiber_sizes_of_surjective_add_hom f fun x ↦
    ⟨(Function.update (0 : (k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem uniform_tower_R : IsLocallyUniform G.R := by
  let f : TowerInputTuple G →+ modularBasisCoordinates D G.rModulus :=
    { toFun := fun t ↦ t.2.2.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact G.unitIntervalMeasure.comp (equal_fiber_sizes_of_surjective_add_hom f fun x ↦ ⟨(0, 0, x, 0), rfl⟩)

theorem large_hybrid_of_lt_cut {k j} (h : j < k) : G.largeHybrid k j = fun ω ↦ liftModularBasisVector b (G.X j ω) := by
  grind [largeHybrid]

theorem large_hybrid_of_ge_cut {k j} (h : ¬ j < k) : G.largeHybrid k j = G.has_nontrivial_field_element j := by
  grind [largeHybrid]

theorem small_hybrid_of_lt_cut (c₀ : ℤ) {k j} (h : j < k) : G.smallHybrid c₀ k j = fun ω ↦ liftModularBasisVector b (G.X j ω) := by
  grind [smallHybrid]

theorem small_hybrid_of_ge_cut_ne_height (c₀ : ℤ) {k j} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.smallHybrid c₀ k j = G.small (G.scaledRTop c₀) j := by
  grind [smallHybrid]

theorem small_hybrid_at_height (c₀ : ℤ) {k} (h : ¬ G.n < k) : G.smallHybrid c₀ k G.n = fun ω ↦ liftModularBasisVector b (G.R ω) := by
  grind [smallHybrid]

theorem large_side_sample_inl {k} (a : Fin k) : largeSideSample G k (.inl a) = G.X a := by
  funext ω
  show reduceBasisCoords b (G.inputModulus a) (G.largeHybrid k a ω) = G.X a ω
  rw [large_hybrid_of_lt_cut G a.2]
  exact reduce_basis_coords_lift b _

theorem small_side_sample_inl (c₀ : ℤ) {k : ℕ} a : smallSideSample G c₀ k (.inl a) = G.X a := by
  funext ω
  show reduceBasisCoords b (G.inputModulus a) (G.smallHybrid c₀ k a ω) = G.X a ω
  rw [small_hybrid_of_lt_cut G c₀ a.2]
  exact reduce_basis_coords_lift b _

theorem reduce_factors_of_factors {Γ : Type} {q} {V : DigitSampleSpace → 𝓞 L} {Z : DigitSampleSpace → Γ} (h : IsDeterminedBy V Z) :
    IsDeterminedBy (fun ω ↦ reduceBasisCoords b q (V ω)) Z :=
  by grind [IsDeterminedBy]

theorem uniform_reduce_congr_modulus {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : DigitSampleSpace → 𝓞 L}
    (hV : IsLocallyUniform (fun ω ↦ reduceBasisCoords b q (V ω))) : IsLocallyUniform (fun ω ↦ reduceBasisCoords b q' (V ω)) := by
  aesop

theorem lift_reduce_congr_modulus {q q'} (h : q = q') t : liftModularBasisVector b (reduceBasisCoords b q t) = liftModularBasisVector b (reduceBasisCoords b q' t) := by
  aesop

theorem large_hybrid_factors_through_high {k} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsDeterminedBy (G.largeHybrid k (k + 1 + j)) (high G k) := by
  rw [large_hybrid_of_ge_cut G (by omega)]
  intro ω ω' e
  refine G.large_factors_through_tail_Z (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i ↦ ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem small_hybrid_factors_through_high (c₀ : ℤ) {k} (hk : k < G.n) (j : Fin (G.n - k)) :
    IsDeterminedBy (G.smallHybrid c₀ k (k + 1 + j)) (high G k) := by
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, small_hybrid_at_height G c₀ (by omega)]
    intro ω ω' e
    show liftModularBasisVector b (G.R ω) = liftModularBasisVector b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [small_hybrid_of_ge_cut_ne_height G c₀ (by omega) ht]
    intro ω ω' e
    refine G.small_factors_through_tail_R c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i ↦ ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem modulus_product_pos : 0 < G.S * G.u * G.B₀ * G.rModulus :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.tower_base_pos)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem input_modulus_le_product i : G.inputModulus i ≤ G.S * G.u * G.B₀ * G.rModulus := (Nat.mul_le_mul_right _ (by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega)).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem base_mul_r_modulus_le_product : G.B₀ * G.rModulus ≤ G.S * G.u * G.B₀ * G.rModulus := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.rModulus = 1 * 1 * G.B₀ * G.rModulus := by ring
    _ ≤ _ := by bound

/-- Bounds the size of any dependent input subfamily by the tower modulus product raised to the corresponding dimension. -/
theorem card_input_subfamily_le_product_pow (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → modularBasisCoordinates D (G.inputModulus a.1)) ≤
      (G.S * G.u * G.B₀ * G.rModulus) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (modularBasisCoordinates D (G.inputModulus a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.rModulus) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ ↦ by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (input_modulus_le_product G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem card_terminal_pair_le_product_pow :
    Fintype.card (modularBasisCoordinates D G.B₀) * Fintype.card (modularBasisCoordinates D G.rModulus) ≤ (G.S * G.u * G.B₀ * G.rModulus) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (base_mul_r_modulus_le_product G) _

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

theorem large_side_inr_factors_through_high {k} (hk : k < G.n) (j : Fin (G.n - k)) : IsDeterminedBy (largeSideSample G k (.inr j)) (high G k) := SplitInputProjections.reduce_factors_of_factors (SplitInputProjections.large_hybrid_factors_through_high G hk j)

theorem small_side_inr_factors_through_high (c₀ : ℤ) {k} (hk : k < G.n) j :
    IsDeterminedBy (smallSideSample G c₀ k (.inr j)) (high G k) := SplitInputProjections.reduce_factors_of_factors (SplitInputProjections.small_hybrid_factors_through_high G c₀ hk j)

theorem uniform_large_side_sample {k} (hk : k < G.n) γ : IsLocallyUniform (largeSideSample G k γ) := by
  rcases γ with a | j
  · rw [SplitInputProjections.large_side_sample_inl]
    exact SplitInputProjections.uniform_tower_input G (by omega)
  · show IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.M (k + 1 + j)) (G.largeHybrid k (k + 1 + j) ω))
    rw [SplitInputProjections.large_hybrid_of_ge_cut G (by omega)]
    exact G.uniform_large_coords (by omega)

/-- Each small side sample is uniform when the terminal multiplier is zero or one. -/
theorem uniform_small_side_sample {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) γ :
    IsLocallyUniform (smallSideSample G c₀ k γ) := by
  rcases γ with a | j
  · rw [SplitInputProjections.small_side_sample_inl]
    exact SplitInputProjections.uniform_tower_input G (by omega)
  · by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine SplitInputProjections.uniform_reduce_congr_modulus (q := G.inputModulus (k + 1 + j)) (by simp_all [smallSideModulus]) ?_
      show IsLocallyUniform (fun ω ↦ reduceBasisCoords b (G.inputModulus (k + 1 + j)) (G.smallHybrid c₀ k (k + 1 + j) ω))
      rw [SplitInputProjections.small_hybrid_of_ge_cut_ne_height G c₀ (by omega) (by omega)]
      exact G.uniform_small_coords hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine SplitInputProjections.uniform_reduce_congr_modulus (q :=           G.rModulus) (by simp_all [smallSideModulus]) ?_
      show IsLocallyUniform (fun ω ↦ reduceBasisCoords b G.rModulus (G.smallHybrid c₀ k (k + 1 + j) ω))
      rw [hn, SplitInputProjections.small_hybrid_at_height G c₀ (by       omega)]
      simp [reduce_basis_coords_lift]
      exact SplitInputProjections.uniform_tower_R G

/-- Lifting a large side sample recovers the corresponding large hybrid value. -/
theorem lift_large_side_eq_hybrid {k} (hk : k < G.n) γ :
    (fun ω ↦ liftModularBasisVector b (largeSideSample G k γ ω)) = G.largeHybrid k (signedRelRank G k γ) := by
  rcases γ with a | j
  · funext ω
    show liftModularBasisVector b (reduceBasisCoords b (G.inputModulus a) (G.largeHybrid k a ω)) = G.largeHybrid k a ω
    rw [SplitInputProjections.large_hybrid_of_lt_cut G a.2]
    exact congrArg (liftModularBasisVector b) (reduce_basis_coords_lift b _)
  · show (fun ω ↦ liftModularBasisVector b (reduceBasisCoords b (G.M (k + 1 + j)) (G.largeHybrid k (k + 1 + j) ω))) = G.largeHybrid k (k + 1 + j)
    rw [SplitInputProjections.large_hybrid_of_ge_cut G (by omega)]
    exact G.lift_reduce_large_eq (by omega)

/-- Lifting a small side sample recovers the corresponding small hybrid value for either permitted terminal multiplier. -/
theorem lift_small_side_eq_hybrid {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k} (hk : k < G.n) γ :
    (fun ω ↦ liftModularBasisVector b (smallSideSample G c₀ k γ ω)) = G.smallHybrid c₀ k (signedRelRank G k γ) := by
  rcases γ with a | j
  · funext ω
    show liftModularBasisVector b (reduceBasisCoords b (G.inputModulus a) (G.smallHybrid c₀ k a ω)) = G.smallHybrid c₀ k a ω
    rw [SplitInputProjections.small_hybrid_of_lt_cut G c₀ a.2]
    exact congrArg (liftModularBasisVector b) (reduce_basis_coords_lift b _)
  · funext ω
    show liftModularBasisVector b (reduceBasisCoords b (smallSideModulus G k (.inr j)) (G.smallHybrid c₀ k (k + 1 + j) ω)) = G.smallHybrid c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [SplitInputProjections.lift_reduce_congr_modulus (q' := G.inputModulus (k + 1 + j)) (by simp_all [smallSideModulus]),
        SplitInputProjections.small_hybrid_of_ge_cut_ne_height G c₀ (by omega) (by omega)]
      exact congrFun (G.lift_reduce_small_eq hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [SplitInputProjections.lift_reduce_congr_modulus (q' := G.rModulus)  (by simp_all [smallSideModulus]), hn,
        SplitInputProjections.small_hybrid_at_height G c₀ (by omega)]
      exact congrArg (liftModularBasisVector b) (reduce_basis_coords_lift b (G.R ω))

/-- Bounds the cardinality of the lower input tuple by a power of the tower modulus product. -/
theorem card_lower_inputs_le_pow k :
    Fintype.card (LowerInputs G k) ≤ (G.S * G.u * G.B₀ * G.rModulus) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (SplitInputProjections.card_input_subfamily_le_product_pow G (fun i ↦ (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (SplitInputProjections.modulus_product_pos G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

/-- Bounds the cardinality of the upper input tuple by a power of the tower modulus product. -/
theorem card_upper_inputs_le_pow k :
    Fintype.card (UpperInputs G k) ≤ (G.S * G.u * G.B₀ * G.rModulus) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.rModulus) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.rModulus) ^ Fintype.card D := Nat.mul_le_mul (SplitInputProjections.card_input_subfamily_le_product_pow G (fun i ↦ k < (i : ℕ))) (SplitInputProjections.card_terminal_pair_le_product_pow G)
    _ = (G.S * G.u * G.B₀ * G.rModulus) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        ring
    _ ≤ _ := Nat.pow_le_pow_right (SplitInputProjections.modulus_product_pos G) (Nat.mul_le_mul_left _ (by omega))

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
    t * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) ≤ sc.T :=by
  have log_size_product_nonneg : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := 
    by positivity
  exact 
  (mul_le_mul_of_nonneg_right ht (log_size_product_nonneg)).trans hF.size_le

theorem pow_le_exp_mul_bound (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.rModulus) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have tower_size_product_pos : 0 < G.S * G.u * G.B₀ * G.rModulus := 
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.tower_base_pos)
      (Nat.pos_of_ne_zero (NeZero.ne _))
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by exact_mod_cast tower_size_product_pos
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact kl_term_le_sub_and_eq_iff hF hm

theorem dim_mul_log_le_T_of_le_product (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {x} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.rModulus) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) :=
        by gcongr
    _ ≤ sc.T := kl_term_le_sub_and_eq_iff hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith))

theorem log_one_add_sum_le_add_log (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {h} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by bound
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by simp
    _ ≤ sc.T := kl_term_le_sub_and_eq_iff hF (by
        nlinarith [one_le_card_basis_index w])

variable (G) in
theorem r_modulus_le_base : G.rModulus ≤ G.B₀ := by
  have h3 : (G.rModulus : ℝ) ≤ w.fieldConstant ^ 4 * G.piHouseBound * (G.rModulus : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.one_le_pi_house_bound)
  exact_mod_cast h3.trans G.scaled_r_modulus_le_base

variable (G) in
theorem base_le_input_modulus a : G.B₀ ≤ G.inputModulus a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem input_modulus_le_size_product a : G.inputModulus a ≤ G.S * G.u * G.B₀ * G.rModulus := by
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.inputModulus a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (G.q₀.2.pos) (by linarith))
    _ = G.S * G.u * G.B₀ := by ring
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem one_add_stride_le_size_product (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.rModulus := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := by bound
  have hu2 :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := by simp
      _ ≤ G.u := Nat.pow_le_pow_right hq G.one_le_tower_exponent
  have hs1 : 1 ≤ G.s := by grind
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.tower_base_pos
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem base_le_level_modulus (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)
end ResidueTowerBounds

open ResidueTowerBounds in
/-- Every large side modulus satisfies the required lower bound in terms of the scale and digit depth. -/
theorem scale_lower_bound_le_large_side_modulus (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n) γ :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (largeSideModulus G k γ : ℝ) := by
  have base_le_level_modulus m : G.B₀ ≤ G.M m := 
    le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)
  refine hF.r_modulus_lower_bound.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (r_modulus_le_base G).trans (base_le_input_modulus G a)
  · exact (r_modulus_le_base G).trans (base_le_level_modulus _)

open ResidueTowerBounds in
/-- Every small side modulus satisfies the required lower bound in terms of the scale and digit depth. -/
theorem scale_lower_bound_le_small_side_modulus (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n)
    γ : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (smallSideModulus G k γ : ℝ) := by
  refine hF.r_modulus_lower_bound.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (r_modulus_le_base G).trans (base_le_input_modulus G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show smallSideModulus G k (.inr j) = G.inputModulus (k + 1 + j) from if_pos h]
      exact (r_modulus_le_base G).trans (base_le_input_modulus G _)
    · rw [show smallSideModulus G k (.inr j) = G.rModulus from if_neg h]

open ResidueTowerBounds in
/-- The dimension times the logarithm of every large side modulus is bounded by T. -/
theorem dim_mul_log_large_side_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n) γ :
    (Fintype.card w.D : ℝ) * Real.log (largeSideModulus G k γ) ≤ sc.T := by
  have level_modulus_le_size_product m : G.M m ≤ G.S * G.u * G.B₀ * G.rModulus := by
    have hq := G.q₀.2.pos
    calc G.M m ≤ G.S * G.B₀ :=
          by bound
      _ ≤ G.S * G.u * G.B₀ :=
          by bound
      _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))
  rcases γ with a | j
  · exact dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (input_modulus_le_size_product G a)
  · exact dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (level_modulus_le_size_product _)

open ResidueTowerBounds in
/-- The dimension times the logarithm of every small side modulus is bounded by T. -/
theorem dim_mul_log_small_side_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n)
    γ : (Fintype.card w.D : ℝ) * Real.log (smallSideModulus G k γ) ≤ sc.T := by
  have r_modulus_le_size_product : G.rModulus ≤ G.S * G.u * G.B₀ * G.rModulus := 
    le_mul_of_one_le_left (Nat.zero_le _)
      (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.tower_base_pos)
  rcases γ with a | j
  · exact dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (input_modulus_le_size_product G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show smallSideModulus G k (.inr j) = G.inputModulus (k + 1 + j) from if_pos h]
      exact dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (input_modulus_le_size_product G _)
    · rw [show smallSideModulus G k (.inr j) = G.rModulus from if_neg h]
      exact dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (r_modulus_le_size_product)

open ResidueTowerBounds in
theorem dim_mul_log_input_modulus_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) k :
    (Fintype.card w.D : ℝ) * Real.log (G.inputModulus k) ≤ sc.T :=
  dim_mul_log_le_T_of_le_product hF (NeZero.pos _) (input_modulus_le_size_product G k)

open ResidueTowerBounds in
/-- The lower input space has cardinality at most the exponential of T. -/
theorem card_lower_inputs_le_exp_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (LowerInputs G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_lower_inputs_le_pow G k)).trans (pow_le_exp_mul_bound hF (by
    grind))

open ResidueTowerBounds in
/-- The upper input space has cardinality at most the exponential of T. -/
theorem card_upper_inputs_le_exp_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (UpperInputs G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_upper_inputs_le_pow G k)).trans (pow_le_exp_mul_bound hF (by
    grind))

open ResidueTowerBounds in
/-- The first upper large side modulus multiplied by the required scale power fits inside the current input modulus. -/
theorem first_large_side_mul_pow_le_input (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (largeSideModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ G.inputModulus k := by
  have hN : G.inputModulus k = G.M (k + 1 + j) * G.u := by
    grind
  calc (largeSideModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.tower_factor_lower_bound (Nat.cast_nonneg _)
    _ = G.inputModulus k := by simp_all

open ResidueTowerBounds in
/-- The first upper small side modulus multiplied by the required scale power fits inside the current input modulus. -/
theorem first_small_side_mul_pow_le_input (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (smallSideModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ G.inputModulus k := by
  have hq := G.q₀.2.pos
  calc (smallSideModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ (smallSideModulus G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.tower_factor_lower_bound (Nat.cast_nonneg _)
    _ ≤ G.inputModulus k := by exact_mod_cast (by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show smallSideModulus G k (.inr j) = G.inputModulus (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show smallSideModulus G k (.inr j) = G.rModulus from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.rModulus * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (r_modulus_le_base G) le_rfl
        _ = G.inputModulus k := by
          grind)

theorem dim_div_u_le_tau_quarter (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.tower_carry_error_le_tau
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  nlinarith

theorem one_div_u_le_tau_quarter (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (ResidueTowerBounds.one_le_card_basis_index w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := dim_div_u_le_tau_quarter hF

open ResidueTowerBounds in
/-- The logarithmic house of the tower stride is bounded by the scale parameter. -/
theorem log_one_add_house_stride_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    simp_all
  rw [hh]
  exact log_one_add_sum_le_add_log hF (Nat.cast_nonneg _) (by exact_mod_cast one_add_stride_le_size_product G (by omega))

open ResidueTowerBounds in
/-- The logarithmic house of each small recursion coefficient, including the terminal adjustment, is bounded by T. -/
theorem log_one_add_house_small_coeff_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have tower_u_le_stride : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)
  have pi_house_bound_le_u : G.piHouseBound ≤ (G.u : ℝ) := 
    (le_mul_of_one_le_left (zero_le_one.trans G.one_le_pi_house_bound) (one_le_pow₀ G.law.one_le)).trans G.le_u
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.piHouseBound := by
    split_ifs
    · exact G.pi_house_le_bound k
    · calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.piHouseBound * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.pi_house_le_bound k) (by rcases hc with rfl | rfl <;> simp) (by positivity) (zero_le_one.trans G.one_le_pi_house_bound)
        _ = G.piHouseBound := mul_one _
  refine log_one_add_sum_le_add_log hF (NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.rModulus : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (one_add_stride_le_size_product G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (tower_u_le_stride)
  linarith [pi_house_bound_le_u]

theorem log_one_add_house_zero_le_T (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  have field_house_zero_eq : NumberField.house (0 : L) = 0 := by
    simpa using NumberField.house_intCast (K := L) (0 : ℤ)
  have shift_budget_nonneg : 0 ≤ sc.T := 
    le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, field_house_zero_eq, add_zero, Real.log_one]
  exact shift_budget_nonneg

end ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
end
noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
namespace TriangularResidueChains
open Shukta Shukta.DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem reduce_basis_coords_add v v' : reduceBasisCoords b m (v + v') = reduceBasisCoords b m v + reduceBasisCoords b m v' := by
  funext j
  simp [reduceBasisCoords]

theorem reduce_modulus_zsmul_eq_zero w : reduceBasisCoords b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [reduceBasisCoords, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem reduce_basis_coords_lift [NeZero m] x : reduceBasisCoords b m (liftModularBasisVector b x) = x := by
  funext j
  simp only [reduceBasisCoords, liftModularBasisVector]
  rw [Module.Basis.repr_sum_self]
  simp

/-- Equal modular basis coordinates imply that the two elements differ by an integer multiple of the modulus. -/
theorem exists_add_zsmul_of_coords_eq {v v'} (h : reduceBasisCoords b m v = reduceBasisCoords b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j ↦ ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' ((fun j ↦
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm) j)]
  ring

theorem modular_repr_mul_congr t {v v'} (h : reduceBasisCoords b m v = reduceBasisCoords b m v') :
    reduceBasisCoords b m (t * v) = reduceBasisCoords b m (t * v') := by
  obtain ⟨w, rfl⟩ := exists_add_zsmul_of_coords_eq b h
  rw [mul_add, mul_smul_comm, reduce_basis_coords_add, reduce_modulus_zsmul_eq_zero, add_zero]

/-- The modular basis coordinates obtained by lifting a vector, multiplying by a ring element and reducing again. -/
def mulResidueCoords t (x : modularBasisCoordinates D m) := reduceBasisCoords b m (t * liftModularBasisVector b x)

theorem reduce_coords_of_eq_add_mul [NeZero m] {v l t v'} (h : v = l + t * v') :
    reduceBasisCoords b m v = reduceBasisCoords b m l + mulResidueCoords b t (reduceBasisCoords b m v') := by
  rw [h, reduce_basis_coords_add]
  unfold mulResidueCoords
  rw [modular_repr_mul_congr b t (reduce_basis_coords_lift b (reduceBasisCoords b m v')).symm]

theorem prob_exists_finset_le_sum {ι : Type} s (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω ↦ ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, uniformEventProb (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [uniformEventProb]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (DigitProbability.eventProb_le_add_of_covered (B := A i) (C := fun ω ↦ ∃ i ∈ s, A i ω) ?_) (by linarith)
    simp_all

variable (n k : ℕ) (a : ℕ → O)

def modularHornerRec (g : ℕ → modularBasisCoordinates D m) : ℕ → modularBasisCoordinates D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + mulResidueCoords b (a (n - (d + 1))) (modularHornerRec g d)
      else g (n - (d + 1))

/-- The modular coordinate at a given level of the backward triangular recursion above a cut. -/
def triangularChain (g : ℕ → modularBasisCoordinates D m) j := modularHornerRec b n k a g (n - j)

theorem triangular_chain_at_top (g : ℕ → modularBasisCoordinates D m) : triangularChain b n k a g n = g n := by
  simp [triangularChain, modularHornerRec]

theorem triangular_chain_of_cut_lt (g : ℕ → modularBasisCoordinates D m) {j} (hkj : k < j) (hjn : j < n) :
    triangularChain b n k a g j = g j + mulResidueCoords b (a j) (triangularChain b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [triangularChain, e1, modularHornerRec, e2, ite_eq_left hkj]
  rfl

theorem triangular_chain_of_le_cut (g : ℕ → modularBasisCoordinates D m) {j} (hkj : ¬ k < j) (hjn : j < n) : triangularChain b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [triangularChain, e1, modularHornerRec, e2, ite_eq_right hkj]

/-- The extension of a finite modular coordinate family to natural indices by zero outside its domain. -/
def extendCoordsByZero (g : Fin (n + 1) → modularBasisCoordinates D m) j := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem extend_coords_of_lt_succ (g : Fin (n + 1) → modularBasisCoordinates D m) {j} hj : extendCoordsByZero n g j = g ⟨j, hj⟩ := by
  grind [extendCoordsByZero]

def upperTriangularBound (g : Fin (n + 1) → modularBasisCoordinates D m) : Fin (n + 1) → modularBasisCoordinates D m := fun j ↦ triangularChain b n k a (extendCoordsByZero n g) j

def modularHornerShift (e : Fin (n + 1) → modularBasisCoordinates D m) : Fin (n + 1) → modularBasisCoordinates D m := fun j ↦
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - mulResidueCoords b (a j) (extendCoordsByZero n e (j + 1)) else e j

theorem horner_eval_mod_eq (g : Fin (n + 1) → modularBasisCoordinates D m) : modularHornerShift b n k a (upperTriangularBound b n k a g) = g := by
  funext ⟨j, hj⟩
  simp [modularHornerShift, upperTriangularBound]
  split_ifs with h
  · have h1 : extendCoordsByZero n (upperTriangularBound b n k a g) (j + 1) = triangularChain b n k a (extendCoordsByZero n g) (j + 1) := by
      rw [extend_coords_of_lt_succ n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, triangular_chain_of_cut_lt b n k a _ h.1 h.2, extend_coords_of_lt_succ n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [triangular_chain_of_le_cut b n k a _ (fun hk ↦ h ⟨hk, hjn⟩) hjn, extend_coords_of_lt_succ n g hj]
    · obtain rfl : j = n := by omega
      rw [triangular_chain_at_top, extend_coords_of_lt_succ _    g hj]

theorem upper_triangular_bound_injective : Function.Injective (upperTriangularBound b n k a (m := m)) :=
  Function.LeftInverse.injective (horner_eval_mod_eq b n k a)

/-- The equivalence on finite modular coordinate families induced by the triangular backward recursion. -/
def triangularChainEquiv [NeZero m] : (Fin (n + 1) → modularBasisCoordinates D m) ≃ (Fin (n + 1) → modularBasisCoordinates D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (upper_triangular_bound_injective b n k a))

/-- Constructs a jointly uniform modular approximation away from the cut with error bounded by the initial and recursive mismatch probabilities. -/
theorem exists_uniform_chain_approx_off_cut [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → DigitSampleSpace → O) {F : DigitSampleSpace → (Fin (n + 1) → modularBasisCoordinates D m)}
    (hF : IsLocallyUniform F) (ε : Fin (n + 1) → ℝ)
    (hFiberMismatchProbBound : ∀ j : Fin (n + 1), uniformEventProb (fun ω ↦ F ω j ≠ reduceBasisCoords b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (hUniformPointwiseBound : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → uniformEventProb (fun ω ↦ H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : DigitSampleSpace → (Fin (n + 1) → modularBasisCoordinates D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω ↦ triangularChainEquiv b n k a (F ω), DigitProbabilityLemmas.locally_uniform_comp_equiv hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = reduceBasisCoords b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → triangularChain b n k a (extendCoordsByZero n (F ω)) j = reduceBasisCoords b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      rw [show j = n by omega, triangular_chain_at_top, htop (by omega), extend_coords_of_lt_succ n _ (Nat.lt_succ_self n)]
      simp_all
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have hScaledKernelIntegrable : extendCoordsByZero n (F ω) j = reduceBasisCoords b m (ℓ j ω) := by
        grind [extendCoordsByZero]
      by_cases hkj : k < j
      · rw [triangular_chain_of_cut_lt b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), hScaledKernelIntegrable]
        exact (reduce_coords_of_eq_add_mul b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [triangular_chain_of_le_cut b n k a _ hkj hjn, hScaledKernelIntegrable, hUniformPointwiseBound j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ triangularChainEquiv b n k a (F ω) j ≠ reduceBasisCoords b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ reduceBasisCoords b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, hSideCondition⟩
    by_contra hc
    push_neg at hc
    exact hSideCondition (key ω (fun j ↦ hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (DigitProbability.uniform_event_prob_mono hsub) (le_trans (DigitProbability.eventProb_le_add_of_covered (fun ω h1 h2 h ↦ h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (prob_exists_finset_le_sum Finset.univ (fun j ω ↦ F ω j ≠ reduceBasisCoords b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ ↦ hFiberMismatchProbBound j)
  · refine le_trans (prob_exists_finset_le_sum (Finset.Ioo k n) (fun j ω ↦ H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj ↦
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    omega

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

def splitProfile {terminalModulus : ℕ} (T : DigitSampleSpace → modularBasisCoordinates D terminalModulus) : (α : Fin G.n ⊕ Fin 1) → DigitSampleSpace → modularBasisCoordinates D (cycleIncidence G terminalModulus α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def localPrimeTriple {terminalModulus : ℕ} (T : DigitSampleSpace → modularBasisCoordinates D terminalModulus) (j : ℕ) : DigitSampleSpace → 𝓞 L :=
  if j < G.n then fun ω ↦ liftModularBasisVector b (G.X j ω) else fun ω ↦ liftModularBasisVector b (T ω)

/-- The additive map combining a tuple of tower inputs and a terminal coordinate into a family indexed by a sum. -/
def appendTerminalHom (terminalModulus : ℕ) : ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D terminalModulus →+
    ((α : Fin G.n ⊕ Fin 1) → modularBasisCoordinates D (cycleIncidence G terminalModulus α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem append_terminal_surjective (terminalModulus : ℕ) : Function.Surjective (appendTerminalHom G terminalModulus) := by
  intro f
  refine ⟨(fun k ↦ f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := by omega
    rfl

/-- The additive projection of the full tower sample tuple onto the original inputs and terminal Z coordinates. -/
def projectInputsZ : ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.B₀ × modularBasisCoordinates D G.rModulus × (Fin G.N → modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀) →+
    ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The additive projection of the full tower sample tuple onto the original inputs and terminal R coordinates. -/
def projectInputsR : ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.B₀ × modularBasisCoordinates D G.rModulus × (Fin G.N → modularBasisCoordinates D G.rModulus × modularBasisCoordinates D G.B₀) →+
    ((k : Fin G.n) → modularBasisCoordinates D (G.inputModulus k)) × modularBasisCoordinates D G.rModulus where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem uniform_inputs_Z : IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), G.Z ω) :=
  IsLocallyUniform.comp G.unitIntervalMeasure (equal_fiber_sizes_of_surjective_add_hom (projectInputsZ G) (by rintro ⟨x, z⟩
                                                                                                              exact ⟨(x, z, 0, 0), rfl⟩))

theorem uniform_inputs_R : IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), G.R ω) :=
  IsLocallyUniform.comp G.unitIntervalMeasure (equal_fiber_sizes_of_surjective_add_hom (projectInputsR G) (by rintro ⟨x, z⟩
                                                                                                              exact ⟨(x, 0, z, 0), rfl⟩))

theorem base_le_input_modulus k : G.B₀ ≤ G.inputModulus k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

/-- Constructs jointly uniform reductions of the tower inputs and terminal sample with separate mismatch bounds for each modulus. -/
theorem exists_uniform_input_reductions {terminalModulus : ℕ} [NeZero terminalModulus] (T : DigitSampleSpace → modularBasisCoordinates D terminalModulus)
    (hT : IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), T ω)) (m : ℕ) [NeZero m] (hComponentBound : m ≤ G.B₀)
    (hMatrixOrIndexCompatibility : m ≤ terminalModulus) :
    ∃ F : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates D m), IsLocallyUniform F ∧ ∀ j : Fin (G.n + 1),
      uniformEventProb (fun ω ↦ F ω j ≠ reduceBasisCoords b m (localPrimeTriple G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / terminalModulus := by
  have uniform_inputs_with_terminal [NeZero terminalModulus] : IsLocallyUniform fun ω α ↦ splitProfile G T α ω := by
    have h := IsLocallyUniform.comp hT (equal_fiber_sizes_of_surjective_add_hom (appendTerminalHom G terminalModulus) (append_terminal_surjective G terminalModulus))
    have e : (fun ω α ↦ splitProfile G T α ω) = (appendTerminalHom G terminalModulus) ∘ (fun ω ↦ ((fun k ↦ G.X k ω), T ω)) := by
      aesop
    simp_all
  have hX := uniform_inputs_with_terminal
  obtain ⟨F', Q, hu, -, he⟩ := locally_uniform_of_interval_shear (fun _ ↦ b) hX (DigitProbability.local_const_variable ()) (DigitProbability.indep_const_of_local hX.1) (by
    rintro (k | _)
    · exact le_trans hComponentBound (base_le_input_modulus G k)
    · exact hMatrixOrIndexCompatibility)
  let e : ((α : Fin G.n ⊕ Fin 1) → modularBasisCoordinates D m × (D → Fin (cycleIncidence G terminalModulus α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → modularBasisCoordinates D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (cycleIncidence G terminalModulus α / m))) :=
    { toFun := fun f ↦ (fun α ↦ (f α).1, fun α ↦ (f α).2)
      invFun := fun p α ↦ (p.1 α, p.2 α)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hIndexedEstimate : ∀ α, uniformEventProb (fun o ↦ F' α o ≠ reduceBasisCoords b m (liftModularBasisVector b (splitProfile G T α o))) ≤
      Fintype.card D * (m : ℝ) / cycleIncidence G terminalModulus α := by
    intro α
    refine le_trans (DigitProbability.uniform_event_prob_mono ?_) (he α)
    intro o hSideCondition heq
    apply hSideCondition
    rw [heq, reduce_basis_coords_add, reduce_modulus_zsmul_eq_zero, add_zero, reduce_basis_coords_lift]
  refine ⟨fun ω j ↦ F' (finSumFinEquiv.symm j) ω,
    DigitProbabilityLemmas.locally_uniform_comp_equiv (DigitProbabilityLemmas.locally_uniform_fst_of_pair (E' := fun o α ↦ Q α o) (DigitProbabilityLemmas.locally_uniform_comp_equiv hu e)) (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : localPrimeTriple G T j = fun ω ↦ liftModularBasisVector b (splitProfile G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold localPrimeTriple
      aesop
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (hIndexedEstimate _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.tower_base_pos) ?_)
    exact_mod_cast base_le_input_modulus G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : localPrimeTriple G T G.n = fun ω ↦ liftModularBasisVector b (splitProfile G T (Sum.inr 0) ω) := by
      unfold localPrimeTriple
      aesop
    aesop

theorem sum_fin_ite_last_eq_mul_add n (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp

end TowerInputReduction
namespace PrimePowerResidueTower
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

/-- The shared hybrid argument: a family equal to the input lifts below the cut and to the lift of the terminal sample `T` at the
top, satisfying the backward chain relation above the cut up to probability `w`, has a jointly uniform modular approximation. -/
theorem exists_uniform_hybrid_approx {q : ℕ} [NeZero q] {T : DigitSampleSpace → modularBasisCoordinates D q}
    (hT : IsLocallyUniform fun ω ↦ ((fun k : Fin G.n ↦ G.X k ω), T ω)) (hq : q ≤ G.B₀) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m]
    {H : ℕ → DigitSampleSpace → 𝓞 L} (a : ℕ → 𝓞 L) (w : ℝ) {β : ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β)
    (hβ' : 1 ≤ (Fintype.card D : ℝ) → G.n * (Fintype.card D * m / G.B₀) + Fintype.card D * m / q + G.n * w ≤ β)
    (hlow : ∀ j < k, H j = fun ω ↦ liftModularBasisVector b (G.X j ω)) (htop : k < G.n → H G.n = fun ω ↦ liftModularBasisVector b (T ω))
    (hchain : ∀ j, k < j → j < G.n → uniformEventProb (fun ω ↦ H j ω ≠ liftModularBasisVector b (G.X j ω) + a j * H (j + 1) ω) ≤ w) :
    ∃ E : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords b m (H j ω)) ≤ β := by
  obtain ⟨E₀, hE₀, -⟩ := exists_uniform_indep_of_local (Fin (G.n + 1) → modularBasisCoordinates D m) (DigitProbability.local_const_variable ())
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨E₀, hE₀, by rw [DigitProbability.eventProb_eq_zero_of_forall_not fun ω ⟨j, _, h⟩ ↦ h (funext isEmptyElim)]; exact hβ⟩
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases hm : m ≤ q
  · obtain ⟨F, hF, hε⟩ := TowerInputReduction.exists_uniform_input_reductions G T hT m (hm.trans hq) hm
    have hl : ∀ j < G.n, TowerInputReduction.localPrimeTriple G T j = fun ω ↦ liftModularBasisVector b (G.X j ω) := fun j hj ↦ ite_eq_left hj
    obtain ⟨E, hE, h⟩ := TriangularResidueChains.exists_uniform_chain_approx_off_cut b G.n k a hk _ H hF _ hε hw
      (fun j hj ↦ (hlow j hj).trans (hl j (by omega)).symm) (fun h ↦ (htop h).trans (ite_eq_right (lt_irrefl _)).symm)
      fun j h1 h2 ↦ hl j h2 ▸ hchain j h1 h2
    refine ⟨E, hE, h.trans ?_⟩
    rw [TowerInputReduction.sum_fin_ite_last_eq_mul_add]
    exact hβ' hd
  · refine ⟨E₀, hE₀, (DigitProbability.finite_entropy_formula _).trans ((hβ' hd).trans' ?_)⟩
    have h1 : (q : ℝ) ≤ Fintype.card D * m := (Nat.cast_le.2 (not_le.1 hm).le).trans (le_mul_of_one_le_left (by positivity) hd)
    exact ((one_le_div (by exact_mod_cast NeZero.pos q)).2 h1).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- Constructs a jointly uniform modular approximation to the large hybrid family away from one level with an explicit mismatch bound. -/
theorem exists_uniform_large_hybrid_approx {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : DigitSampleSpace → (Fin (G.n + 1) → modularBasisCoordinates D m), IsLocallyUniform E ∧
      uniformEventProb (fun ω ↦ ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ reduceBasisCoords b m (G.largeHybrid k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) :=
  G.exists_uniform_hybrid_approx (TowerInputReduction.uniform_inputs_Z G) le_rfl hk m (fun _ ↦ ((G.s : ℕ) : 𝓞 L)) (Fintype.card D / G.u) (by positivity) (by positivity)
    (fun _ ↦ sub_nonneg.1 (by ring_nf; positivity)) (fun j hj ↦ ite_eq_left hj)
    (fun h ↦ (ite_eq_right (by omega)).trans (funext (ResidueRecursion.large_at_height_eq_lift_Z G)))
    fun j h1 h2 ↦ by unfold largeHybrid; split_ifs <;> first | omega | exact G.prob_large_step_failure_le h2

end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.TowerCoordinateSplit
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace OmittedLevelReductions

theorem uniform_family_comp_injective {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : DigitSampleSpace → ι → modularBasisCoordinates D m} (hE : IsLocallyUniform E) {f : σ → ι}
    (hf : Function.Injective f) : IsLocallyUniform (fun o γ ↦ E o (f γ)) := by
  classical
  let φ : (ι → modularBasisCoordinates D m) →+ (σ → modularBasisCoordinates D m) :=
    { toFun := fun x γ ↦ x (f γ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact hE.comp (equal_fiber_sizes_of_surjective_add_hom φ (fun y ↦
    ⟨Function.extend f y 0, funext fun γ ↦ hf.extend_apply y 0 γ⟩))

/-- The size and carry bounds control the small hybrid approximation error including its additional terminal term. -/
theorem small_hybrid_error_le_tau_quarter {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hCombinedCardBound : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    bound
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    bound
  grind

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- The finite tower index corresponding to a lower or upper coordinate with the cut index omitted. -/
def skipCutIndex {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨signedRelRank G k γ, by
    rcases γ with a | j
    · simp [signedRelRank]
      omega
    · simp [signedRelRank]
      omega⟩

theorem skip_cut_index_injective {k : ℕ} (hk : k < G.n) : Function.Injective (skipCutIndex G hk) := by
  intro γ γ' h
  have h' : signedRelRank G k γ = signedRelRank G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · aesop
  · simp [signedRelRank, Sum.elim_inr] at h'
    omega
  · simp [signedRelRank, Sum.elim_inr] at h'
    omega
  · simp [signedRelRank] at h'
    aesop

theorem skip_cut_index_ne_cut {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((skipCutIndex G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · simp [skipCutIndex, signedRelRank]
    omega
  · simp [skipCutIndex, signedRelRank]
    omega

section
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

theorem coe_r_modulus_le_base : (G.rModulus : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.piHouseBound := G.one_le_pi_house_bound
  have hq : (0 : ℝ) ≤ G.rModulus := Nat.cast_nonneg _
  calc (G.rModulus : ℝ) = 1 * 1 * G.rModulus := by ring
    _ ≤ c ^ 4 * G.piHouseBound * G.rModulus := by gcongr
    _ ≤ G.B₀ := G.scaled_r_modulus_le_base
end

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
  refine ⟨fun p o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) (galoisResidueHom (w.primePowerResidueHom P hP' sc.n)) (E₀ o (OmittedLevelReductions.skipCutIndex G hk p.1)) p.2,
    ?_, fun α τ' ↦ ?_⟩
  · convert joint_uniform_galois_residues (w.coordinate_prime_discriminant_coprime P hP') (w.primePowerResidueHom P hP' sc.n) (w.binaryFormBasisPolynomial 1)
      (OmittedLevelReductions.uniform_family_comp_injective hAuxiliaryUniform (OmittedLevelReductions.skip_cut_index_injective G hk))
  refine le_trans (DigitProbability.uniform_event_prob_mono fun o ho ↦ ⟨OmittedLevelReductions.skipCutIndex G hk α, OmittedLevelReductions.skip_cut_index_ne_cut G hk α, fun heq ↦ ho ?_⟩)
    (hpr.trans ?_)
  · exact OmittedLevelReductions.small_hybrid_error_le_tau_quarter (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
      (by exact_mod_cast NeZero.pos _) (by exact_mod_cast NeZero.pos _) (by exact_mod_cast ResidueTowerBounds.r_modulus_le_base G)
      (by rw [Nat.cast_pow]; exact hF.prime_power_error_le_tau_eighth P hP) hF.tower_carry_error_le_tau
  · dsimp only
    rw [heq, eval_reduced_basis_coords, galois_residue_hom_apply, hV]
    simp only [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP']
    rfl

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
  exists_side_digit_reduction hF hk hP (lift_small_side_eq_hybrid G hc hk) fun m _ ↦ G.exists_uniform_hybrid_approx (TowerInputReduction.uniform_inputs_R G)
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

/-- The deterministic backward small residue recursion evaluated on a terminal element and a sequence of modular coordinates. -/
private def smallRecOnData (t : 𝓞 L) (y : ∀ k : ℕ, modularBasisCoordinates D (G.inputModulus k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => liftModularBasisVector b (reduceBasisCoords b (G.inputModulus (G.n - (j + 1)))
      (liftModularBasisVector b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * smallRecOnData t y j))

private theorem small_rec_eq_rec_on_data top {ω j} (hj : j ≤ G.n) {y : ∀ k : ℕ, modularBasisCoordinates D (G.inputModulus k)}
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = G.X m ω) : G.smallRecOnData (top ω) y j = G.smallResidueRec top j ω := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [smallResidueRec, smallRecOnData, ih (by omega) fun m h1 h2 ↦ h m (by omega) h2, h (G.n - (j + 1)) le_rfl (by omega)]

private theorem small_rec_data_step t y {k} (hk : k < G.n) :
    G.smallRecOnData t y (G.n - k) =
      liftModularBasisVector b (reduceBasisCoords b (G.inputModulus k) (liftModularBasisVector b (y k) + G.π k * G.smallRecOnData t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := by simp_all
  grind [smallRecOnData]

/-- The product of the tower input coordinate spaces, the two terminal spaces and all replicated terminal pairs. -/
private abbrev RawTowerSamples :=
  ((k : Fin G.n) → modularBasisCoordinates D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × modularBasisCoordinates D G.B₀ ×
    modularBasisCoordinates D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → modularBasisCoordinates D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × modularBasisCoordinates D G.B₀)

/-- The extension of the finite tuple of tower inputs by zero at levels beyond the tower height. -/
private def extendTowerInputs (x : (k : Fin G.n) → modularBasisCoordinates D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, modularBasisCoordinates D (G.inputModulus k) :=
  fun k ↦ if h : k < G.n then x ⟨k, h⟩ else 0

/-- The transformation replacing each original input by its small recursive residue with zero terminal value and preserving the other samples. -/
private def zeroTopTransform (t : G.RawTowerSamples) : G.RawTowerSamples :=
  ((fun k ↦ reduceBasisCoords b (G.inputModulus k) (G.smallRecOnData 0 (G.extendTowerInputs t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

/-- The triangular transformation replacing inputs with zero terminal residues is injective. -/
private theorem zero_top_transform_injective : Function.Injective G.zeroTopTransform := by
  have reduce_small_rec_data_step t y {k} (hk : k < G.n) : reduceBasisCoords b (G.inputModulus k) (G.smallRecOnData t y (G.n - k)) =
        y k + reduceBasisCoords b (G.inputModulus k) (G.π k * G.smallRecOnData t y (G.n - (k + 1))) := by
    rw [G.small_rec_data_step t y hk, reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift]
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp [zeroTopTransform] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.smallRecOnData 0 (G.extendTowerInputs x) (G.n - k) = G.smallRecOnData 0 (G.extendTowerInputs x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp [G.small_rec_data_step 0 _ k.2, reduce_basis_coords_lift] at e ⊢
    simp_all
  have hDerivedComparison : ∀ k : Fin G.n,
      G.smallRecOnData 0 (G.extendTowerInputs x) (G.n - (k + 1)) = G.smallRecOnData 0 (G.extendTowerInputs x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    aesop
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [reduce_small_rec_data_step 0 (G.extendTowerInputs x) k.2, reduce_small_rec_data_step 0 (G.extendTowerInputs x') k.2, hDerivedComparison k] at e
  simpa [extendTowerInputs] using (add_right_cancel e)

/-- When both recursions avoid wraparound, their difference equals the suffix product times the terminal lift. -/
private theorem small_add_suffix_mul_top_of_no_wrap ω : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ ↦ 0) i ω = liftModularBasisVector b (G.X i ω) + G.π i * G.small (fun _ ↦ 0) (i + 1) ω ∧
      G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) i ω =
        liftModularBasisVector b (G.X i ω) + G.π i * G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) (i + 1) ω) →
    G.small (fun _ ↦ 0) k ω + G.suffixProduct k * liftModularBasisVector b (G.R ω) = G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have hIndexBound : k = G.n := by omega
    subst hIndexBound
    rw [ResidueRecursion.small_at_height_eq_top, ResidueRecursion.small_at_height_eq_top]
    simp [suffixProduct]
  | succ d ih =>
    intro k hd hk hno
    have hIndexBound : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 hSecondIndexCondition ↦ hno i (by omega) hSecondIndexCondition)
    obtain ⟨hw0, hSmallStepWithR⟩ := hno k le_rfl hIndexBound
    have hPi : G.suffixProduct k = G.π k * G.suffixProduct (k + 1) := Finset.prod_eq_prod_Ico_succ_bot hIndexBound _
    rw [hw0, hSmallStepWithR, ← h1, hPi]
    ring

/-- Constructs a sample symmetry realizing the zero terminal recursion and approximately realizing the translated recursion while fixing the remaining tower data. -/
theorem exists_action_realizing_small_residues : ∃ γ : DigitRenamingGroup,
    (∀ k < G.n, renameDigits γ (G.X k) = fun ω ↦ reduceBasisCoords b (G.inputModulus k) (G.small (fun _ ↦ 0) k ω)) ∧ renameDigits γ G.R = G.R ∧
      renameDigits γ G.Z = G.Z ∧ (∀ j < G.N, renameDigits γ (G.rCopies j) = G.rCopies j ∧ renameDigits γ (G.zCopies j) = G.zCopies j) ∧
      ∀ k < G.n, uniformEventProb (fun ω ↦ liftModularBasisVector b (renameDigits γ (fun ω ↦ translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.R ω))) ω) ≠
        G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.RawTowerSamples ≃ G.RawTowerSamples := Equiv.ofBijective G.zeroTopTransform G.zero_top_transform_injective.bijective_of_finite
  have hU := DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure e
  obtain ⟨γ, hγ⟩ := conj' G.unitIntervalMeasure.1 hU.1 (DigitProbabilityLemmas.same_law_of_locally_uniform G.unitIntervalMeasure hU)
  have hc := fun ω ↦ congrFun hγ ω
  have hX : ∀ k < G.n, renameDigits γ (G.X k) = fun ω ↦ reduceBasisCoords b (G.inputModulus k) (G.small (fun _ ↦ 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.RawTowerSamples ↦ t.1 ⟨k, hk⟩) (hc ω)
    refine h1.trans ?_
    change reduceBasisCoords b (G.inputModulus k) (G.smallRecOnData 0 (G.extendTowerInputs (fun k : Fin G.n ↦ G.X k ω)) (G.n - k)) = _
    congr 1
    exact G.small_rec_eq_rec_on_data (fun _ ↦ 0) (Nat.sub_le G.n k) fun m _ h ↦ by simp [extendTowerInputs, h]
  have hR : renameDigits γ G.R = G.R := funext fun ω ↦ congrArg (fun t : G.RawTowerSamples ↦ t.2.2.1) (hc ω)
  have integerNodeProjectiveConv := funext fun ω ↦ congrArg (fun t : G.RawTowerSamples ↦ t.2.1) (hc ω)
  have hcop : ∀ j < G.N, renameDigits γ (G.rCopies j) = G.rCopies j ∧ renameDigits γ (G.zCopies j) = G.zCopies j := fun j hj ↦
    ⟨funext fun ω ↦ congrArg (fun t : G.RawTowerSamples ↦ (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω ↦ congrArg (fun t : G.RawTowerSamples ↦ (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, integerNodeProjectiveConv, hcop, fun k hk ↦ ?_⟩
  have hw0 := fun i (hi : i < G.n) ↦ G.prob_small_step_failure_le (c₀ := 0) (Or.inl rfl) hi
  have hSmallStepWithR := fun i (hi : i < G.n) ↦ G.prob_small_step_failure_le (c₀ := 1) (Or.inr rfl) hi
  unfold scaledRTop at hw0 hSmallStepWithR
  simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul] at hw0 hSmallStepWithR
  refine (DigitProbability.uniform_event_prob_mono fun ω hω ↦ ?_).trans ((TriangularResidueChains.prob_exists_finset_le_sum (Finset.Ico k G.n) fun i ω ↦
      G.small (fun _ ↦ 0) i ω ≠ liftModularBasisVector b (G.X i ω) + G.π i * G.small (fun _ ↦ 0) (i + 1) ω ∨
        G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) i ω ≠
          liftModularBasisVector b (G.X i ω) + G.π i * G.small (fun ω ↦ liftModularBasisVector b (G.R ω)) (i + 1) ω).trans
    ((Finset.sum_le_sum fun i hi ↦ (DigitProbability.eventProb_le_add_of_covered fun _ h1 h2 h ↦ h.elim h1 h2).trans
      (add_le_add (hw0 i (Finset.mem_Ico.1 hi).2) (hSmallStepWithR i (Finset.mem_Ico.1 hi).2))).trans ?_))
  · by_contra hno
    push Not at hno
    refine hω ?_
    have h1 := G.small_add_suffix_mul_top_of_no_wrap ω (G.n - k) k rfl hk.le fun i h1 h2 ↦ hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    show liftModularBasisVector b (translateModularCoords b (renameDigits γ (G.X k) ω) (G.suffixProduct k * liftModularBasisVector b (renameDigits γ G.R ω))) = _
    rw [hX k hk, hR, translateModularCoords, ← reduce_basis_coords_add, h1, ResidueRecursion.small_eq_lift_step G _ hk ω, reduce_basis_coords_lift]
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le G.n k)) (by positivity)).trans_eq (by ring)

end PrimePowerResidueTower
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

def lam : DigitSampleSpace → 𝓞 L := fun ω ↦ ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * liftModularBasisVector b (G.X k ω)

def top (j : ℕ) : DigitSampleSpace → modularBasisCoordinates D (G.M 0) := fun ω ↦
  reduceBasisCoords b (G.M 0) (lam G ω + G.weightedSuffixSum * liftModularBasisVector b (G.rCopies j ω) + (G.S : 𝓞 L) * liftModularBasisVector b (G.zCopies j ω))

/-- Multiplication by a natural number carries equal residue coordinates to equal coordinates modulo the correspondingly multiplied modulus. -/
theorem reduce_mul_congr_mul_modulus {q q' : ℕ} s (hq : q' = s * q) {y y'}
    (h : reduceBasisCoords b q y = reduceBasisCoords b q y') : reduceBasisCoords b q' ((s : 𝓞 L) * y) = reduceBasisCoords b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp [reduceBasisCoords] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem lift_reduce_lift_of_eq_modulus {p q : ℕ} [NeZero p] (h : p = q) (x : modularBasisCoordinates D p) :
    liftModularBasisVector b (reduceBasisCoords b q (liftModularBasisVector b x)) = liftModularBasisVector b x := by
  subst h
  rw [reduce_basis_coords_lift]

theorem large_rec_eq_lift_reduce ω (m : ℕ) :
    G.largeResidueRec m ω = liftModularBasisVector b (reduceBasisCoords b (G.M (G.n - m)) (G.largeResidueRec m ω)) := by
  cases m with
  | zero => exact (lift_reduce_lift_of_eq_modulus (by grind) (G.Z ω)).symm
  | succ m =>
    simp [PrimePowerResidueTower.largeResidueRec]
    rw [reduce_basis_coords_lift]

/-- Expands a large recursive residue modulo its level modulus as a weighted tail sum plus the scaled terminal contribution. -/
theorem reduce_large_rec_eq_weighted_sum ω {m} (hm : m ≤ G.n) :
    reduceBasisCoords b (G.M (G.n - m)) (G.largeResidueRec m ω) =
      reduceBasisCoords b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * liftModularBasisVector b (G.X k ω) + (G.s : 𝓞 L) ^ m * liftModularBasisVector b (G.Z ω)) := by
  induction m with
  | zero => aesop
  | succ m ih =>
    have ih := ih (by omega)
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [PrimePowerResidueTower.largeResidueRec]
    rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_mul_congr_mul_modulus G.s (by
      simp only [PrimePowerResidueTower.M]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring) ih, ← reduce_basis_coords_add,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (liftModularBasisVector b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' ↦ ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

/-- The initial large residue is the reduced lift of the weighted input sum plus the scaled terminal Z lift. -/
theorem large_zero_eq_lift_lam_add_top (ω : DigitSampleSpace) :
    G.has_nontrivial_field_element 0 ω = liftModularBasisVector b (reduceBasisCoords b (G.M 0) (lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      liftModularBasisVector b (reduceBasisCoords b (G.M k₁) t) = liftModularBasisVector b (reduceBasisCoords b (G.M k₂) t) := by
    simp
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * liftModularBasisVector b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * liftModularBasisVector b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * liftModularBasisVector b (G.Z ω) := by
    simp [lam, hS]
  show G.largeResidueRec (G.n - 0) ω = _
  rw [Nat.sub_zero, large_rec_eq_lift_reduce G ω G.n, reduce_large_rec_eq_weighted_sum G ω le_rfl, hsum]
  bound

theorem exists_reindexing_extension {j} (hj : j < G.N) : ∃ g : DigitRenamingGroup,
    (∀ k < G.n, renameDigits g (G.X k) = fun ω ↦ translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ∧ renameDigits g G.Z = G.zCopies j := by
  classical
  obtain ⟨hNextXBudgetLe, hZRCopiesUniform, hI⟩ := locally_uniform_pair_iff.mp G.unitIntervalMeasure
  obtain ⟨integerNodeProjectiveConv, hRAndCopiesUniform, -⟩ := locally_uniform_pair_iff.mp hZRCopiesUniform
  obtain ⟨-, hCs, -⟩ := locally_uniform_pair_iff.mp hRAndCopiesUniform
  have hInputSideIndep :=
    hI.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h ↦ congrArg (fun p ↦ p.2.2 ⟨j, hj⟩) h
  have hV := locally_uniform_pair_iff.mpr ⟨hNextXBudgetLe, integerNodeProjectiveConv, (hI.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h ↦ congrArg Prod.fst h)⟩
  obtain ⟨hS, hSI⟩ := Indep.shearTransform hNextXBudgetLe hInputSideIndep fun w ↦
    Equiv.addRight (fun k ↦ reduceBasisCoords b (G.inputModulus k) (G.suffixProduct k * liftModularBasisVector b w.1))
  have hV' := locally_uniform_pair_iff.mpr ⟨hS, (DigitProbabilityLemmas.locally_uniform_snd_of_pair (((locally_uniform_pi_iff (E := fun i : Fin G.N ↦ fun ω ↦ (G.rCopies i ω, G.zCopies i ω))).mp hCs).1 ⟨j, hj⟩)), (hSI.mono (DigitProbabilityLemmas.determined_by_refl _)
    (fun ω ω' h ↦ congrArg Prod.snd h))⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hV hV')
  refine ⟨g, fun k hk ↦ ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end ShuktaAnalysis.Field.TowerResidueCopies
namespace ShuktaAnalysis.Field.TowerResidueCopies
open Shukta Shukta.DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem house_prod_le_pow_card s (g : ℕ → 𝓞 L) {H} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- Translating an input by its suffix product times a replicated R lift causes wraparound with probability at most the reciprocal of u. -/
theorem prob_suffix_shift_wrap_le {j k} (hj : j < G.N) (hk : k < G.n) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (G.X k ω) (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω))) ≠ liftModularBasisVector b (G.X k ω) + G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i ↦ modularBasisCoordinates D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (modularBasisCoordinates D G.B₀ × modularBasisCoordinates D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → modularBasisCoordinates D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × modularBasisCoordinates D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have hDiagonalWitness := DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure e
  obtain ⟨hScaleOrUniform, -, hind⟩ := (locally_uniform_pair_iff
    (E := fun ω ↦ (e ((fun i ↦ G.X i ω), G.Z ω, G.R ω,
      fun i ↦ (G.rCopies i ω, G.zCopies i ω))).1)
    (E' := fun ω ↦ (e ((fun i ↦ G.X i ω), G.Z ω, G.R ω,
      fun i ↦ (G.rCopies i ω, G.zCopies i ω))).2)).mp hDiagonalWitness
  have hF : IsDeterminedBy (fun ω ↦ G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) (fun ω ↦ (e ((fun i ↦ G.X i ω), G.Z ω,
      G.R ω, fun i ↦ (G.rCopies i ω, G.zCopies i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p ↦ (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.rCopies j ω = G.rCopies j ω' := h2
    simp_all
  have hInputKUniform := hScaleOrUniform
  have hFamilyCompatibility := hind.mono (fun _ _ h ↦ h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.inputModulus k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 := G.law.one_le
  have hBasisCardLeT := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have hPiHouseBoundNonneg : 0 ≤ G.piHouseBound := by linarith [G.one_le_pi_house_bound]
  have hPi : NumberField.house ((G.suffixProduct k : 𝓞 L) : L) ≤ G.piHouseBound ^ (G.n - k) := by
    have := house_prod_le_pow_card (Finset.Ico k G.n) G.π hPiHouseBoundNonneg G.pi_house_le_bound
    rw [Nat.card_Ico] at this
    bound
  have hK0 : 0 ≤ c ^ 3 * G.piHouseBound ^ (G.n - k) * (G.rModulus : ℝ) :=
    by positivity
  have hB : ∀ ω, basisCoeffMaxAbs b (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) ≤ ⌊c ^ 3 * G.piHouseBound ^ (G.n - k) * (G.rModulus : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (basisCoeffMaxAbs b (G.suffixProduct k * liftModularBasisVector b (G.rCopies j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.suffixProduct k : 𝓞 L) : L) * basisCoeffMaxAbs b (liftModularBasisVector b (G.rCopies j ω)) :=
          G.law.basis_max_coeff_mul_le _ _
      _ ≤ c ^ 3 * G.piHouseBound ^ (G.n - k) * (G.rModulus : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) (by
      exact_mod_cast (basis_max_coeff_lift_lt_modulus b (G.rCopies j ω)).le) (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg hPiHouseBoundNonneg _))
  have hKu : c ^ 4 * G.piHouseBound ^ (G.n - k) * (G.rModulus : ℝ) * (G.u : ℝ) ≤ (G.inputModulus k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := by simp_all
    have hm' : G.n - k - 1 = m := by omega
    have hUniformIndexBounds : (G.inputModulus k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [PrimePowerResidueTower.inputModulus, PrimePowerResidueTower.u, PrimePowerResidueTower.s]
      rw [hm']
      push_cast
      ring
    have hle := G.scaled_r_modulus_le_base
    have hRoundedSizeRelation : G.piHouseBound ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have hThirdDirectionNe : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      simp_all
    rw [hUniformIndexBounds, hm, pow_succ]
    calc c ^ 4 * (G.piHouseBound ^ m * G.piHouseBound) * (G.rModulus : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.piHouseBound * (G.rModulus : ℝ)) * (G.piHouseBound ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          by bound
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (prob_lift_translate_ne_add_le b hInputKUniform hFamilyCompatibility hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.piHouseBound ^ (G.n - k) * (G.rModulus : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.piHouseBound ^ (G.n - k) * (G.rModulus : ℝ)) * (G.u : ℝ) :=
        by bound
    _ ≤ (G.inputModulus k : ℝ) := by linarith
    _ = 1 * (G.inputModulus k : ℝ) := by ring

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
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)} with hTowerIdealDef
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with hModulusIdealDef
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have hNZeroCastNeZero : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have hStridePowerMemSpan : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have hTowerIdealNeBot := fun h ↦ (Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)) ((Submodule.eq_bot_iff _).1 h _ hStridePowerMemSpan)
  have hIdealProductNeBot : 𝔞 * 𝔫 ≠ ⊥ := by
    simp_all
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have hBezoutCombinationEqOne : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    simp_all
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ ↦ (z : 𝓞 L)) hBezoutCombinationEqOne
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : modularBasisCoordinates D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, liftModularBasisVector b r - x r ∈ 𝔫 := by
    refine ⟨fun r ↦ ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * liftModularBasisVector b r, fun r ↦ ?_, fun r ↦ ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hStridePowerMemSpan)
    · have he : liftModularBasisVector b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * liftModularBasisVector b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * liftModularBasisVector b r) := by
        grind
      rw [he, hModulusIdealDef]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨boundedRep, hRepresentativeClass, hsize⟩ := G.law.scalar_extension_comparison hIdealProductNeBot
  have hc := le_trans zero_le_one G.law.one_le
  have hIdealProductLeTower : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have hIdealProductLeModulus : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r ↦ boundedRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r ↦ ⟨?_, ?_, ?_⟩⟩
  · have hy := Ideal.Quotient.eq.1 (hRepresentativeClass (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (hIdealProductLeTower hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := Ideal.Quotient.eq.1 (hRepresentativeClass (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (hIdealProductLeModulus hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (reduce_basis_coords_eq_zero_iff b N₀ _).2 hmem
    calc reduceBasisCoords b N₀ (boundedRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = reduceBasisCoords b N₀ ((boundedRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - liftModularBasisVector b r) + liftModularBasisVector b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [reduce_basis_coords_add, hz, reduce_basis_coords_lift, zero_add]
  · calc (basisCoeffMaxAbs b (boundedRep (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left (by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) (by
    rw [map_mul, hModulusIdealDef, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)) (by positivity)
      _ = A * N₀ := by rw [one_div]
                       exact Real.pow_rpow_inv_natCast (by positivity) hd) hc
      _ = c * A * N₀ := by ring

end ShuktaAnalysis.Field.TowerResidueCopies
end
end
end
