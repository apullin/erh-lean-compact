module

public import Valuation.Local.DominatedRealizations

/-! Proves purity and Gaussian tail ranks for limiting local steps and transfers valuation homogeneity to their shift defects. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f)
variable (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f) {x : IndexedPartitionFiltration N}

include hQ hf hp
private theorem base_pow_mem_lattice : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem approxStep_mem_C (hx : Q x) β t : R.approxStep x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.base_pow_mem_lattice hQ hf hp) (R.T.shift_mem_closed _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem approxStep_antitone (hx : Q x) β : Antitone (R.approxStep x β) := fun s _ hst ↦
  le_inf inf_le_left (R.approxStep_mono_scale hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem limitStep_is_inf_and_local_conv (hx : Q x) (β : ℝ) : R.T.IsClosedInf (Set.range (R.approxStep x β)) (R.upperRayWithBot x β) ∧
    ∀ φ, R.T.toRelativeRankSubspaceSystem.IsReductionCompatible atTop (R.approxStep x β) fun _ ↦ R.T.truncateAtLevel φ (R.upperRayWithBot x β) :=
  ClosedSubspaceSystem.closedInf_spec_antitone_curve (R.approxStep_mem_C hQ hf hp hx β) (R.approxStep_antitone hQ hf hp hx β)
private theorem limitStep_mem_C (hx : Q x) β : R.upperRayWithBot x β ∈ R.T.C Unit := (R.limitStep_is_inf_and_local_conv hQ hf hp hx β).1.1
private theorem limitStep_le_approxStep (hx : Q x) β t : R.upperRayWithBot x β ≤ R.approxStep x β t :=
  (R.limitStep_is_inf_and_local_conv hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
open Real in
private theorem local_shift_limitStep_eq_mul_tail (hx : Q x) β {φ} (hφ : 0 ≤ φ) :
    R.T.local_scalar_map_eq_valuation_shift (R.upperRayWithBot x β) φ = φ * gaussianTailProb x.norm β := by
  refine tendsto_nhds_unique (ClosedSubspaceSystem.tendsto_local_shift_of_local_conv (R.limitStep_mem_C hQ hf hp hx β) (R.limitStep_le_approxStep hQ hf hp hx β)
    ((R.limitStep_is_inf_and_local_conv hQ hf hp hx β).2 φ)) (((tendsto_gaussian_excess_diff_eq_tail x.norm β hφ).comp
      tendsto_exp_atTop).congr fun t ↦ ?_)
  rw [Function.comp_apply, approxStep, R.local_shift_inf_o_eq_excess_diff hQ hf hp (hQ.scale hx (exp_pos t)) _ hφ,
    (hQ.plus hx).norm_scale_eq_mul (exp_pos t)]
/-- The limiting step subspace is pure and its rank equals the Gaussian tail probability. -/
theorem limitStep_pure_and_rank_eq_tail (hx : Q x) β :
    R.T.IsSaturatedSubspace (R.upperRayWithBot x β) ∧ R.T.endomorphismRank (R.upperRayWithBot x β) = gaussianTailProb x.norm β := by
  have e : R.T.endomorphismRank (R.upperRayWithBot x β) = gaussianTailProb x.norm β := (R.local_shift_limitStep_eq_mul_tail hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(ClosedSubspaceSystem.isSaturated_iff_linear_valuationShift (R.limitStep_mem_C hQ hf hp hx β) ?_).2 fun φ hφ ↦ by
    rw [e, R.local_shift_limitStep_eq_mul_tail hQ hf hp hx β hφ], e⟩
  rw [ClosedSubspaceSystem.subspace_pow_unit_eq]
  exact (R.limitStep_le_approxStep hQ hf hp hx β 0).trans inf_le_left
theorem limitStep_antitone (hx : Q x) : Antitone (R.upperRayWithBot x) := fun β β' h ↦
  (R.limitStep_is_inf_and_local_conv hQ hf hp hx β).1.2.2 _ (R.limitStep_mem_C hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.limitStep_le_approxStep hQ hf hp hx β' t).trans (inf_le_inf_left _ (ClosedSubspaceSystem.shift_anti_closed
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
open Real in
set_option linter.unusedVariables false in
theorem limitStep_scale_eq (hx : Q x) {ξ} (hξ : 0 < ξ) β : R.upperRayWithBot (x.scaleFiltration ξ) (ξ * β) = R.upperRayWithBot x β := by
  have e : R.approxStep (x.scaleFiltration ξ) (ξ * β) = R.approxStep x β ∘ fun t ↦ t + log ξ := by
    funext t
    simp only [Function.comp_apply, approxStep, IndexedPartitionFiltration.scale_scale_eq_mul, exp_add, exp_log hξ,
        mul_assoc]
  simp only [upperRayWithBot, e, (add_right_surjective (log ξ)).range_comp]
open ClosedSubspaceSystem in
theorem limitStep_zero_eq_ite (β : ℝ) : R.upperRayWithBot IndexedPartitionFiltration.inducedConstruction β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.limitStep_pure_and_rank_eq_tail hQ hf hp hQ.zero β
  rw [IndexedPartitionFiltration.norm_zeroFiltration_eq_zero, gaussian_tail_zero_eq_indicator] at hr
  split_ifs at hr ⊢
  · refine (hP.saturated_eq_of_le_of_rank_le isSaturated_base_pow_and_rank.1 ?_ ?_).trans (subspace_pow_unit_eq _)
    · rw [subspace_pow_unit_eq]; exact (R.limitStep_le_approxStep hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, isSaturated_base_pow_and_rank.2]; simp
  · exact (isSaturated_bot_and_rank_zero.1.saturated_eq_of_le_of_rank_le hP bot_le (by rw [hr, isSaturated_bot_and_rank_zero.2])).symm
open ClosedSubspaceSystem in
theorem unitSubspace_is_sup_shifted_limitStep (hx : Q x) : R.T.IsClosedSup (Set.range fun β ↦ R.T.approx_tensor_pow (-β) (R.upperRayWithBot x β)) (R.U x) := by
  have hr := R.limitStep_pure_and_rank_eq_tail hQ hf hp hx
  have hi : ∀ b, R.T.endomorphismRank (R.upperRayWithBot x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      gaussianTailProb x.norm b - if b < 0 then 1 else 0 := fun b ↦ by simp [(hr b).2]
  obtain ⟨n, hn, hs, statusFlagWeight⟩ := exists_lattice_closedSup_integral (fun b ↦ (hr b).1) (R.limitStep_antitone hQ hf hp hx)
    ((integrable_gaussian_tail_sub_indicator x.norm).congr (.of_forall fun b ↦ (hi b).symm))
  have hU := R.mem x hx
  have le := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.upperRayWithBot x b ≤ R.T.approx_tensor_pow b (R.U x) := by
      simpa [approxStep, IndexedPartitionFiltration.scale_filtration_one] using (R.limitStep_le_approxStep hQ hf hp hx b 0).trans inf_le_right
    calc R.T.approx_tensor_pow (-b) (R.upperRayWithBot x b) ≤ R.T.approx_tensor_pow (-b) (R.T.approx_tensor_pow b (R.U x)) :=
          (shift_le_shift_iff_closed _ (R.limitStep_mem_C hQ hf hp hx b) (R.T.shift_mem_closed _ _ hU)).2 h1
      _ = R.U x := by rw [← shift_add_closed _ _ hU, neg_add_cancel, shift_zero_closed hU])
  have h0 := (R.exists_filtered_elem_of_tail_bound hQ hf (fun I y y' ϑ h h' h'' ↦ (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have hComponentIdentity : R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = 0 := by
    rw [statusFlagWeight]; exact (integral_congr_ae (.of_forall hi)).trans (integral_gaussian_tail_sub_indicator_zero _)
  obtain rfl : n = R.U x := by
    by_contra hSideCondition
    exact (R.T.toShiftedLatticeSystem.defect_strictMono Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.mem_unit_sublattice hx⟩ from
      lt_of_le_of_ne le fun h ↦ hSideCondition (congrArg Subtype.val h))).ne (hComponentIdentity.trans h0.symm)
  exact hs
open Set in
theorem act_limitStep_equivariant (a : R.T.SubspaceSystemAction (finiteRenamingGroup N)) (ha : ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    g (hx : Q x) β : a.app g (R.upperRayWithBot x β) = R.upperRayWithBot (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [ClosedSubspaceSystem.subspace_pow_unit_eq] using a.o g Unit
  have e : a.app g '' range (R.approxStep x β) = range (R.approxStep (x.move g.1) β) := by
    rw [← range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, approxStep, approxStep, a.meet_closed g (R.base_pow_mem_lattice hQ hf hp) (R.T.shift_mem_closed _ _ (R.mem _ hs)),
      a.approx_tensor_pow _ _ _ (R.mem _ hs), ha g _ hs, IndexedPartitionFiltration.scale_move_comm, ho]
  have h := a.action_preserves_isClosedInf g (by rintro _ ⟨t, rfl⟩; exact R.approxStep_mem_C hQ hf hp hx β t) (R.limitStep_is_inf_and_local_conv hQ hf
      hp hx β).1
  rw [e] at h
  refine h.eq_of_same_limit_data ?_
  rw [upperRayWithBot, ClosedSubspaceSystem.closedInf]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
open SubspaceSystem ClosedSubspaceSystem in
private theorem tendsto_local_shift_approxStep_comb {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → IndexedPartitionFiltration N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) φ :
    Tendsto (fun t ↦ R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.approxStep (y i) (b i) t) φ) atTop
      (𝓝 (R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.upperRayWithBot (y i) (b i)) φ)) :=
  tendsto_local_shift_of_local_conv (matrixSup_mem_closed v fun i ↦ R.limitStep_mem_C hQ hf hp (hy i) (b i))
    (fun t ↦ Finset.sup_mono_fun fun i _ ↦ Sub.subspace_vector_image_mono _ (R.limitStep_le_approxStep hQ hf hp (hy i) (b i) t))
    (local_conv_int_matrix_comb v fun i ↦ (R.limitStep_is_inf_and_local_conv hQ hf hp (hy i) (b i)).2 φ)
open Real SubspaceSystem ClosedSubspaceSystem IndexedPartitionFiltration PositiveSubspaceTerm in
set_option linter.unusedVariables false in
/-- Transfers positive homogeneity of integer valuations to local shift defects of level subspaces. -/
theorem local_shift_homog_of_val_homog {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = inducedConstruction ∧ x' a = inducedConstruction) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → HasStdBasisCols v → f ⟨v, fun i ↦ (x' (a i)).scaleFiltration (ξ i), fun i ↦ c * β i⟩ =
        c * f ⟨v, fun i ↦ (x (a i)).scaleFiltration (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.upperRayWithBot (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.upperRayWithBot (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have ho := R.base_pow_mem_lattice hQ hf hp
  have hs : ∀ {y : IndexedPartitionFiltration N}, Q y → ∀ t, Q (y.scaleFiltration (exp t)) := fun hy t ↦ hQ.scale hy
      (exp_pos t)
  let V : (idxType × ℝ) × ℝ → R.T.Sub Unit := fun p ↦ R.T.approx_tensor_pow p.2 (R.U ((x p.1.1).scaleFiltration (exp
      p.1.2)))
  let V' : (idxType × ℝ) × ℝ → R.T.Sub Unit := fun p ↦ R.T.approx_tensor_pow (c * p.2) (R.U ((x' p.1.1).scaleFiltration (exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : PositiveSubspaceTerm ℤ _ ι) ↦ positiveTerm_defect_and_rel_scale R.T.toShiftedLatticeSystem
      R.T.toShiftedLatticeSystem V V'
    (fun p ↦ shift_mem_lattice _ (R.mem_unit_sublattice (hs (hx _) _))) (fun p ↦ shift_mem_lattice _ (R.mem_unit_sublattice (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α statusFlagWeight ↦
    R.eval_sub_scale_eq hQ (fun p : idxType × ℝ ↦ (x p.1).scaleFiltration (exp p.2)) (fun p ↦ (x' p.1).scaleFiltration
        (exp p.2))
      (fun p ↦ hs (hx _) _) (fun p ↦ hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', scale_filtration_one]⟩ c
      (fun v a β statusFlagWeight ↦ e v (fun i ↦ (a i).1) (fun i ↦ exp (a i).2) β (fun i ↦ exp_pos
          _) statusFlagWeight) hc v statusFlagWeight
      (fun j ↦ (α j).1) (fun j ↦ (α j).2)) E P
  have key : ∀ t, R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.approxStep (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.approxStep (x (a i)) (b i) t) φ := fun t ↦ by
    obtain ⟨P, hP⟩ := exists_repeat_pow (R := ℤ) (((a₀, 0), φ) : (idxType × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := exists_term_int_comb_sup v
      (fun i ↦ .infComapTerm 1 (.gen (((a₀, 0), 0) : (idxType × ℝ) × ℝ)) (.gen ((a i, t), exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, exp t * (c * b i) = c * (exp t * b i) := fun i ↦ mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', eval, Sub.subspace_pullback_one, h₀, h₀', exp_zero, scale_filtration_one, R.U_zero,
      mul_zero, shift_zero_closed ho, RelativeRankSubspaceSystem.rel_sup_right_eq] at h
    simp only [local_scalar_map_eq_valuation_shift, approxStep, hm, shift_pow_closed _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendsto_local_shift_approxStep_comb hQ hf hp v (fun i ↦ hx' (a i)) (fun i ↦ c * b i)
      (c * φ))
    (((R.tendsto_local_shift_approxStep_comb hQ hf hp v (fun i ↦ hx (a i)) b φ).const_mul c).congr fun t ↦ (key
        t).symm)
end LocalSubspaceRealization

end Shukta
