module

public import Shukta.Valuation.Local.DominatedRealizations

/-! Proves purity and Gaussian tail ranks for limiting local steps and transfers valuation homogeneity to their shift defects. -/

@[expose] public section

namespace Shukta
open Real ClosedSubspaceSystem Set IndexedPartitionFiltration SubspaceSystem PositiveSubspaceTerm

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N}

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f) {x : IndexedPartitionFiltration N}

include hQ hf hp
private theorem approxStep_mem_C (hx : Q x) β t : approxStep R x β t ∈ C _ Unit :=
  (C _ Unit).inf_mem (U_zero R ▸ mem R _ hQ.zero) (shift_mem_closed _ _ _ (mem R _ (hQ.scale hx (exp_pos t))))
theorem approxStep_antitone (hx : Q x) β : Antitone (R.approxStep x β) := fun s _ h ↦
  le_inf inf_le_left (approxStep_mono_scale R hQ hf hp hx (exp_pos s) (by gcongr) β)
private def limitStep_is_inf_and_local_conv (hx : Q x) β :=
  closedInf_spec_antitone_curve (approxStep_mem_C R hQ hf hp hx β) (approxStep_antitone R hQ hf hp hx β)
/-- The limiting step subspace is pure and its rank equals the Gaussian tail probability. -/
theorem limitStep_pure_and_rank_eq_tail (hx : Q x) β :
    R.T.IsSaturatedSubspace (R.upperRayWithBot x β) ∧ R.T.endomorphismRank (R.upperRayWithBot x β) = gaussianTailProb x.norm β :=
  have ⟨⟨m, l, _⟩, c⟩ := limitStep_is_inf_and_local_conv R hQ hf hp hx β
  have H φ (hφ : 0 ≤ φ) := tendsto_nhds_unique (tendsto_local_shift_of_local_conv m (l _ ⟨·, rfl⟩) (c φ))
    (((tendsto_gaussian_excess_diff_eq_tail x.norm β hφ).comp tendsto_exp_atTop).congr fun t ↦ by
      simp [approxStep, local_shift_inf_o_eq_excess_diff R hQ hf hp (hQ.scale hx (exp_pos t)) _ hφ,
        (hQ.plus hx).norm_scale_eq_mul (exp_pos t)])
  have e : endomorphismRank _ _ = _ := (H 1 zero_le_one).trans (one_mul _)
  ⟨(isSaturated_iff_linear_valuationShift m ((l _ ⟨0, rfl⟩).trans
    (inf_le_left.trans (subspace_pow_unit_eq _).ge))).2 (e ▸ H · ·), e⟩
theorem limitStep_antitone (hx : Q x) : Antitone (R.upperRayWithBot x) := fun β β' h ↦
  have L := limitStep_is_inf_and_local_conv R hQ hf hp hx
  (L β).1.2.2 _ (L β').1.1 (forall_mem_range.2 fun t ↦ ((L β').1.2.1 _ ⟨t, rfl⟩).trans
    (inf_le_inf_left _ (shift_anti_closed (by gcongr) (mem R _ (hQ.scale hx (exp_pos t))))))
theorem limitStep_scale_eq (hx : Q x) {ξ} (hξ : 0 < ξ) β : R.upperRayWithBot (x.scaleFiltration ξ) (ξ * β) = R.upperRayWithBot x β := by
  unfold upperRayWithBot
  rw [← (add_right_surjective (log ξ)).range_comp (approxStep R x β)]
  congr 2
  funext t
  simp [approxStep, scale_scale_eq_mul, exp_add, exp_log hξ, mul_assoc]
theorem limitStep_zero_eq_ite (β : ℝ) : R.upperRayWithBot IndexedPartitionFiltration.inducedConstruction β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := limitStep_pure_and_rank_eq_tail R hQ hf hp hQ.zero β
  rw [norm_zeroFiltration_eq_zero, gaussian_tail_zero_eq_indicator] at hr
  split_ifs at hr ⊢
  · exact (hP.saturated_eq_of_le_of_rank_le isSaturated_base_pow_and_rank.1 hP.2.1 (by simp [hr, isSaturated_base_pow_and_rank])).trans (subspace_pow_unit_eq _)
  · exact (isSaturated_bot_and_rank_zero.1.saturated_eq_of_le_of_rank_le hP bot_le (hr.trans_le isSaturated_bot_and_rank_zero.2.ge)).symm
theorem unitSubspace_is_sup_shifted_limitStep (hx : Q x) : R.T.IsClosedSup (Set.range fun β ↦ R.T.approx_tensor_pow (-β) (R.upperRayWithBot x β)) (R.U x) :=
  have hr := limitStep_pure_and_rank_eq_tail R hQ hf hp hx
  have hU := mem R x hx
  have ⟨n, hn, hs, d⟩ := exists_lattice_closedSup_integral (hr · |>.1) (limitStep_antitone R hQ hf hp hx)
    (by simpa [hr] using integrable_gaussian_tail_sub_indicator _)
  eq_of_le_of_defect_le_closed hn (mem_unit_sublattice R hx) (hs.2.2 _ hU (forall_mem_range.2 fun b ↦
    ((shift_le_shift_iff_closed _ (hr b).1.1 (shift_mem_closed _ b _ hU)).2 (by
      simpa [scale_filtration_one, upperRayWithBot] using ((limitStep_is_inf_and_local_conv R hQ hf hp hx b).1.2.1 _ ⟨0, rfl⟩).trans inf_le_right)).trans_eq
    (by simp [← shift_add_closed _ _ hU, shift_zero_closed hU]))) (by
      simp [(exists_filtered_elem_of_tail_bound R hQ hf (le_of_eq <| hp · · · · · · ·) hx).choose_spec.2, d, hr,
        integral_gaussian_tail_sub_indicator_zero]) ▸ hs
theorem act_limitStep_equivariant (a : R.T.SubspaceSystemAction (finiteRenamingGroup N)) (ha : ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    g (hx : Q x) β : a.app g (R.upperRayWithBot x β) = R.upperRayWithBot (x.move g.1) β :=
  have e : a.app g '' range (approxStep R x β) = range (approxStep R (x.move g.1) β) := by
    rw [← range_comp]
    congr 1
    funext t
    have hs := hQ.scale hx (exp_pos t)
    simp [approxStep, a.meet_closed g (U_zero R ▸ mem R _ hQ.zero) (shift_mem_closed _ _ _ (mem R _ hs)),
      a.approx_tensor_pow _ _ _ (mem R _ hs), ha g _ hs, scale_move_comm, subspace_pow_unit_eq _ ▸ a.o g Unit]
  (e ▸ a.action_preserves_isClosedInf g (forall_mem_range.2 (approxStep_mem_C R hQ hf hp hx β))
    (limitStep_is_inf_and_local_conv R hQ hf hp hx β).1).eq_of_same_limit_data (limitStep_is_inf_and_local_conv R hQ hf hp (hQ.move hx g.2) β).1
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
  have ho := U_zero R ▸ mem R _ hQ.zero
  have H {y : idxType → _} (hy : ∀ i, Q (y i)) (b : κ → ℝ) φ := let L i := limitStep_is_inf_and_local_conv R hQ hf hp (hy (a i)) (b i)
    tendsto_local_shift_of_local_conv (matrixSup_mem_closed v (L · |>.1.1)) (fun t ↦ Finset.sup_mono_fun fun i _ ↦
      Sub.subspace_vector_image_mono _ ((L i).1.2.1 _ ⟨t, rfl⟩)) (local_conv_int_matrix_comb v (L · |>.2 φ))
  refine tendsto_nhds_unique (H hx' (c * b ·) (c * φ)) (((H hx b φ).const_mul c).congr fun t ↦ ?_)
  obtain ⟨P, hP⟩ := exists_repeat_pow (R := ℤ) ((a₀, (0 : ℝ)), φ) ρ
  obtain ⟨E, hE⟩ := exists_term_int_comb_sup v (fun i ↦ .infComapTerm 1 (.gen ((a₀, 0), 0)) (.gen ((a i, t), exp t * b i))) P
  have h := (positiveTerm_defect_and_rel_scale _ _
    (fun p : (idxType × ℝ) × ℝ ↦ approx_tensor_pow _ p.2 (U R (scaleFiltration (exp p.1.2) (x p.1.1))))
    (fun p ↦ approx_tensor_pow _ (c * p.2) (U R (scaleFiltration (exp p.1.2) (x' p.1.1))))
    (fun p ↦ shift_mem_lattice _ (mem_unit_sublattice R (hQ.scale (hx _) (exp_pos _))))
    (fun p ↦ shift_mem_lattice _ (mem_unit_sublattice R (hQ.scale (hx' _) (exp_pos _)))) ⟨c, hc.le⟩
    (fun v α w ↦ eval_sub_scale_eq R hQ (fun p : idxType × ℝ ↦ scaleFiltration (exp p.2) (x p.1)) (fun p ↦ scaleFiltration (exp p.2) (x' p.1))
      (fun p ↦ hQ.scale (hx _) (exp_pos _)) (fun p ↦ hQ.scale (hx' _) (exp_pos _)) ⟨(a₀, 0), by simp [h₀, h₀', scale_filtration_one]⟩ c
      (fun v a β ↦ e v (Prod.fst ∘ a) (exp ∘ Prod.snd ∘ a) β fun _ ↦ exp_pos _) hc v w (Prod.fst ∘ α) (Prod.snd ∘ α)) E P).2
  rw [hE, hE, hP, hP] at h
  simp [eval, h₀, h₀', scale_filtration_one, U_zero R, shift_zero_closed ho, RelativeRankSubspaceSystem.rel_sup_right_eq,
    local_scalar_map_eq_valuation_shift, approxStep, mul_left_comm, shift_pow_closed _ ho] at h ⊢
  erw [h, ENNReal.toReal_mul]
  rfl
end LocalSubspaceRealization

end Shukta
