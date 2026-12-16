module

public import Valuation.Local.PrimePlaceData
import ShuktaDegree.LatticeDegrees
import RankedSubspace.ConstraintRealization

/-! Composes prime localization with residue-field reduction to construct Shukta reduction data over the prime field. -/

@[expose] public section

namespace Shukta.ShuktaConstructionData.PrimeLocalData
variable {Z : ShuktaConstructionData} {P} [hP : Fact P.Prime] (D : Z.PrimeLocalData P)
open RankedSubspaceSystem ShiftedIntervalQuotient RelativeRankSubspaceSystem
local notation "𝓛" => D.localizationMorphism.localSubspaceOrderHom
local notation "𝓗" S => And.left (And.left (D.localizationMorphism.pure S))
local notation "𝓞" S => And.left (And.right (And.left (D.localizationMorphism.pure S)))
local notation "𝓡" f:max S:max => f _ (𝓗 S) (𝓞 S)

/-- Produces ShuktaReductionData over ZMod P from prime-local realization data at P. -/
theorem nonempty_zmod_reduction_data : Nonempty (ShuktaReductionData Z.toFilteredSubspaceSystem2 D.localizationMorphism (ZMod P)) := by
  have p := hP.1
  obtain ⟨r⟩ := D.R.T.nonempty_zmod_reduction P (D.has_prime_shift_action p)
  obtain ⟨a, hlg, ha⟩ := r.exists_equivariant_group_action ZMod.intCast_surjective D.act
  have hR {ι} [Fintype ι] (S : Z.M.Sub ι) := (D.localizationMorphism.pure S).2 ▸ 𝓡 r.reduce_preserves_rank S
  have hact g ι [Fintype ι] (S : Z.M.Sub ι) := (D.exists_equivariant_local_action p g S ▸ 𝓡 (ha g ι) S).symm
  have hI {S S' : Z.M.Sub Unit} (h : 𝓛 (S ⊔ S') = 𝓛 S ⊔ 𝓛 S') :
      subspaceRank (r.ρ (𝓛 S) ⊓ r.ρ (𝓛 S')) = subspaceRank (S ⊓ S') := by
    rw [← add_right_inj (subspaceRank (S ⊔ S')), subspace_rank_modular, ← hR, h, 𝓡 (𝓡 r.reduce_sup_of_bounded_closed S) S', subspace_rank_modular, hR, hR]
  exact ⟨⟨(⟨hR, (D.localizationMorphism.local_subspace_map_top (ι := Unit) Z.rep.mass ▸ r.reduce_base_pow_eq_top :), (hact · Unit · |>.symm),
      fun _ _ hx hx' _ _ ↦ hI (D.loc_step_sup_exact p hx hx' _ _),
      fun cp _ _ _ _ v x a' h ↦ by
        obtain ⟨w, rfl⟩ := ZMod.intCast_surjective.comp_left.comp_left v
        have := D.prime_local_rank_power_invariant p cp w x a' h
        simp only [← D.loc_step_eq_limit, (cp.hasFiniteSupport_replication_pow <| h ·),
          ← r.reduce_preserves_rank _ (D.R.T.matrixSup_mem_closed w fun i ↦ 𝓗 _) (Finset.sup_le fun i _ ↦ map_le_base_pow_of_le _ (𝓞 _)),
          r.reduce_matrix_sup_subspace w fun i ↦ ⟨𝓗 _, 𝓞 _⟩, matrixSupSubspace_eq_iSup] at this
        assumption⟩ : Z.toFilteredSubspaceSystem2.FilteredReductionHom _ (r.ρ.comp 𝓛) ⟨a, hlg⟩).shukta_witness_of_extremal_flat, r.ρ.comp 𝓛, hR, fun _ _ _ ↦ rfl, hact,
    fun S S' ↦ (D.localizationMorphism.degree_direct_sum_of_generated S S' ▸ 𝓡 (𝓡 r.reduce_direct_sum S) S' :),
    fun t S ↦ by
      erw [← 𝓡 (r.reduce_matrix_map t) S]
      exact ⟨r.ρ.monotone (D.localizationMorphism.map t S), (r.reduced_rel_eq_rel_truncate (𝓗 _) (𝓞 _) (D.R.T.map_mem_closed t _ (𝓗 S)) (map_le_base_pow_of_le t (𝓞 S))).trans_le (rel_le_rel_of_right_ge _ _ le_sup_left)⟩⟩⟩
