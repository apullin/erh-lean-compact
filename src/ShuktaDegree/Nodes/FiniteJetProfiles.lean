module

public import ShuktaDegree.LatticeDegrees
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import Filtration.Partition.EntropyInputs

/-! Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints. -/

@[expose] public section

open scoped ENNReal
noncomputable section
namespace Shukta.FiniteJetPairings
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem matrix_map_add_le_sup {R} [CommRing R] {M : SubspaceSystem.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  simp [subspace_le_iff_coe_le, generated_subspace_action_add, Submodule.map_add_le]

/-- Congruent integer matrices have images contained in one another after adding the shift determined by the modulus valuation. -/
theorem map_le_sup_shift_of_entry_congr {ℓ} (hT : T.IsPadicScalingAt ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.approx_tensor_pow (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + c • (1 : Matrix κ κ ℤ) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext
    simp [← hs]
  have hO := T.map_mem_closed (Matrix.of s) _ base_pow_mem_closed
  rw [ht]
  refine (matrix_map_add_le_sup _ _ Y).trans (sup_le_sup_left ((subspace_map_mono _ hY).trans ?_) _)
  rw [← subspace_map_map_eq_mul, hT _ hO c hc]
  exact (shift_le_shift_iff_closed _ hO base_pow_mem_closed).2 (matrix_map_pow_le _ T.o)

open RelativeRankSubspaceSystem SaturationCalculus

/-- For a saturated subspace, the two relative ranks from truncation sum to the shift parameter times its endomorphism rank. -/
theorem rel_truncation_add_rel_eq_rank_mul (hI : T.IsSaturatedSubspace I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.approx_tensor_pow q I) + T.rel Y (T.approx_tensor_pow q (T.o.pow ι)) = ENNReal.ofReal (q * T.endomorphismRank I) := by
  rw [← hI.rel_shift_closed_eq hq, ← rel_saturated_shift_base_eq hI hq,
    rel_shift_base_eq_truncate_add hY, truncateAtLevel]
  congr 1
  conv_rhs => rw [← T.rel_eq_rel_inf_right, sup_comm, ← inf_sup_assoc_of_le _ hY, hI.2.2 q hq, sup_comm]

/-- Equal-rank saturated subspaces with the same ambient truncation have equal relative truncation losses. -/
theorem rel_truncation_eq_of_same_reduction (hI : T.IsSaturatedSubspace I) (hI' : T.IsSaturatedSubspace I') (hr : T.endomorphismRank I = T.endomorphismRank I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.approx_tensor_pow q (T.o.pow ι) = Y' ⊔ T.approx_tensor_pow q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.approx_tensor_pow q I) = T.rel I' (Y' ⊔ T.approx_tensor_pow q I') := by
  apply (ENNReal.add_left_inj (rel_le_base_shift_ne_top (hY.trans hI.2.1) hq)).1
  rw [rel_truncation_add_rel_eq_rank_mul hI hY hq, hr, ← rel_sup_right_eq _ Y, h, rel_sup_right_eq,
    rel_truncation_add_rel_eq_rank_mul hI' hY' hq]

/-- An integer multiple of the shift increases the relative truncation loss by at most that multiple. -/
theorem rel_shift_mul_nat_le_mul_rel (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.approx_tensor_pow (n * q) I) ≤ n * T.rel I (Y ⊔ T.approx_tensor_pow q I) := by
  induction n with
  | zero => simp [shift_zero_closed hI, T.rel_eq_zero_of_le le_sup_right]
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, shift_add_closed _ q hI]
    refine (rel_triangle_bound _ _ _ _).trans (add_le_add ih ?_)
    have hShift := T.shift_mem_closed q I hI
    rw [T.rel_sup_eq_of_le le_sup_left, ← rel_shift_closed_eq (n * q) hI ((T.C ι).sup_mem hY hShift),
      shift_sup_closed _ hY hShift]
    exact T.rel_le_rel_of_right_ge _ (sup_le_sup_right (T.shift_le_self_of_nonneg _ (by positivity) _ hY) _)

/-- Successive shift inclusions along a saturated chain bound its relative rank increment by the shift times the endomorphism rank increment. -/
theorem rel_chain_add_initial_rank_le {H : ℕ → T.Sub ι} (pure : ∀ i, T.IsSaturatedSubspace (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.approx_tensor_pow q (H (i + 1)) ≤ H i ⊔ Z) n :
    T.rel (H n) Z + ENNReal.ofReal (q * T.endomorphismRank (H 0)) ≤ ENNReal.ofReal (q * T.endomorphismRank (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have hRank := rel_truncation_add_rel_eq_rank_mul (pure (n + 1)) (mono n) hq
    have hn := pure n
    rw [rel_saturated_shift_base_eq hn hq, hn.rel_shift_closed_eq hq] at hRank
    rw [← hRank]
    refine (add_le_add (rel_triangle_bound _ _ (H n ⊔ Z) _) le_rfl).trans ?_
    rw [rel_sup_right_eq, add_assoc]
    exact add_le_add (rel_le_rel_of_right_ge _ _ (sup_le le_sup_left (step n))) ih

end Shukta.FiniteJetPairings
