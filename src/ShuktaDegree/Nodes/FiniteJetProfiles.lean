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
  change S.1.map (generated_subspace_action M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [generated_subspace_action_add_apply]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

/-- Congruent integer matrices have images contained in one another after adding the shift determined by the modulus valuation. -/
theorem map_le_sup_shift_of_entry_congr {ℓ} (hT : T.IsPadicScalingAt ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.approx_tensor_pow (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.map_mem_closed _ _ base_pow_mem_closed
  rw [ht]
  refine (matrix_map_add_le_sup _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [subspace_map_map_eq_mul]; exact subspace_map_mono _ hY
    _ = T.approx_tensor_pow (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.approx_tensor_pow (padicValInt ℓ c) (T.o.pow κ) := (shift_le_shift_iff_closed _ hO base_pow_mem_closed).2 (matrix_map_pow_le _ T.o)

/-- For a saturated subspace, the two relative ranks from truncation sum to the shift parameter times its endomorphism rank. -/
theorem rel_truncation_add_rel_eq_rank_mul (hI : T.IsSaturatedSubspace I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.approx_tensor_pow q I) + T.rel Y (T.approx_tensor_pow q (T.o.pow ι)) = ENNReal.ofReal (q * T.endomorphismRank I) := by
  have hCharacterizingCondition : T.rel Y (T.approx_tensor_pow q (T.o.pow ι)) = T.rel (Y ⊔ T.approx_tensor_pow q I) (T.approx_tensor_pow q I) := by
    rw [RelativeRankSubspaceSystem.rel_sup_right_eq]
    refine RelativeRankSubspaceSystem.rel_eq_of_inf_eq _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [hCharacterizingCondition, ← T.rel_add le_sup_right (sup_le hY (T.shift_le_self_of_nonneg q hq I hI.1)), LocalMatrixDefect.rel_saturated_shift_self_eq hI hq]

/-- Equal-rank saturated subspaces with the same ambient truncation have equal relative truncation losses. -/
theorem rel_truncation_eq_of_same_reduction (hI : T.IsSaturatedSubspace I) (hI' : T.IsSaturatedSubspace I') (hr : T.endomorphismRank I = T.endomorphismRank I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.approx_tensor_pow q (T.o.pow ι) = Y' ⊔ T.approx_tensor_pow q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.approx_tensor_pow q I) = T.rel I' (Y' ⊔ T.approx_tensor_pow q I') := by
  have e := rel_truncation_add_rel_eq_rank_mul hI hY hq
  have e' := rel_truncation_add_rel_eq_rank_mul hI' hY' hq
  rw [← RelativeRankSubspaceSystem.rel_sup_right_eq _ Y, h, RelativeRankSubspaceSystem.rel_sup_right_eq, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

open RelativeRankSubspaceSystem in
/-- An integer multiple of the shift increases the relative truncation loss by at most that multiple. -/
theorem rel_shift_mul_nat_le_mul_rel (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.approx_tensor_pow (n * q) I) ≤ n * T.rel I (Y ⊔ T.approx_tensor_pow q I) := by
  induction n with
  | zero => simp [shift_zero_closed hI, T.rel_eq_zero_of_le le_sup_right]
  | succ n ih =>
    have hShiftedSubspaceCondition := T.shift_mem_closed q I hI
    have hSuccessorTruncationRelLe : T.rel (Y ⊔ T.approx_tensor_pow (n * q) I) (Y ⊔ T.approx_tensor_pow ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.approx_tensor_pow q I) := by
      rw [rel_sup_eq_of_le _ le_sup_left,
        ← rel_shift_closed_eq ((n : ℝ) * q) hI ((T.C ι).supClosed hY hShiftedSubspaceCondition),
        shift_sup_closed _ hY hShiftedSubspaceCondition, show T.approx_tensor_pow ((n + 1 : ℕ) * q) I = T.approx_tensor_pow (n * q) (T.approx_tensor_pow q I) by
          rw [← shift_add_closed _ _ hI]; push_cast; ring_nf]
      exact rel_le_rel_of_right_ge _ _ (sup_le_sup_right (T.shift_le_self_of_nonneg _ (by positivity) Y hY) _)
    refine (rel_triangle_bound _ _ _ _).trans ((add_le_add ih hSuccessorTruncationRelLe).trans_eq ?_)
    push_cast; ring

open RelativeRankSubspaceSystem in
/-- Successive shift inclusions along a saturated chain bound its relative rank increment by the shift times the endomorphism rank increment. -/
theorem rel_chain_add_initial_rank_le {H : ℕ → T.Sub ι} (pure : ∀ i, T.IsSaturatedSubspace (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.approx_tensor_pow q (H (i + 1)) ≤ H i ⊔ Z) n :
    T.rel (H n) Z + ENNReal.ofReal (q * T.endomorphismRank (H 0)) ≤ ENNReal.ofReal (q * T.endomorphismRank (H n)) := by
  induction n with
  | zero => rw [T.rel_eq_zero_of_le h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.approx_tensor_pow q (T.o.pow ι)) = ENNReal.ofReal (q * T.endomorphismRank (H n)) := by
      rw [← T.rel_eq_rel_inf_right, (pure n).2.2 q hq, LocalMatrixDefect.rel_saturated_shift_self_eq (pure n) hq]
    have e := rel_truncation_add_rel_eq_rank_mul (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (rel_triangle_bound _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [rel_sup_right_eq, add_assoc]
    exact add_le_add (rel_le_rel_of_right_ge _ _ (sup_le le_sup_left (step n))) ih

end Shukta.FiniteJetPairings
