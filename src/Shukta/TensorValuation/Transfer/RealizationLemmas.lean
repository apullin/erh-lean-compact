module

public import Shukta.TensorValuation.Transfer.ProductCoordinateModels

/-! Provides auxiliary transfer results used in discrete filtration matrix realization. -/

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open PartitionChainModels

variable {F : Flat} {r} (h : IsFiltrationTransferLimit F r)
include h

theorem IsFiltrationTransferLimit.monotoneMajorant (I : Finset BinaryIndex) (x : Bool → IndexedPartitionFiltration BinaryIndex) (hx : ∀ j, (x j).ShiftedLatticeFiltration)
    (hc : IndexedPartitionFiltration.IsChainCompatible I (x false) (x true)) :
    HasGaussianRayModel r (fun j ↦ scaleFiltrationRay (x j)) (fun j ↦ scaleFiltrationRay (x j))
      fun j j' ↦ IndexedPartitionFiltration.filtrationInnerProd I (x j) (x j') := by
  have hP {j} : IsSupportedValidFiltration I (x j) := ⟨hx j, j.rec hc.1 hc.2.1⟩
  obtain ⟨c, u, v, hu, hv⟩ := exists_common_partition_chain hP hP hc
  have hL {j} : c.IsAdmissibleReindexing (x j) (j.rec u v) := j.rec hu hv
  obtain ⟨n, hR, hn⟩ := exists_filtration_setoid_frame c
  refine gaussian_paths_of_coordinate_limits F n c.e c.entropy_drop_pos hn _ (fun _ ↦ hL.nonneg)
    (fun j k ↦ (hL.filtrationInnerProd hL hP hP).symm) fun b a m ↦ (h I _ _ m (fun _ ↦ hP.scaleFiltrationRay _) fun _ ↦ hP.scaleFiltrationRay _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono hR)] with j ⟨R⟩
  have hS {j} {y : ℝ≥0} := (R.eq_of_matching_invariants (hL.scaleFiltrationRay y.2) ((@hP j).scaleFiltrationRay _).1.1).up
  rw [← exp_matrix_pairing_pullback_equiv F R.e]
  exact exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ hS _) (fun i ↦ hS _) m

open IndexedPartitionFiltration Sum in
theorem IsFiltrationTransferLimit.add (I I' : Finset BinaryIndex) x x' (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x')
    (hd : Disjoint I I') :
    HasGaussianRayModel r (fun j ↦ scaleFiltrationRay (![x, x', x.add x'] j)) (fun j ↦ scaleFiltrationRay (![x, x', x.add x'] j))
      !![filtrationInnerProd I x x, 0, filtrationInnerProd I x x;
        0, filtrationInnerProd I' x' x', filtrationInnerProd I' x' x';
        filtrationInnerProd I x x, filtrationInnerProd I' x' x',
        filtrationInnerProd I x x + filtrationInnerProd I' x' x'] := by
  obtain ⟨c, u, -, hu, -⟩ := exists_common_partition_chain hx hx hx.chain_compatible_self_of_supported
  obtain ⟨d, v, -, hv, -⟩ := exists_common_partition_chain hx' hx' hx'.chain_compatible_self_of_supported
  obtain ⟨n, hR, hn⟩ := exists_filtration_setoid_frame c
  obtain ⟨n', hR', hn'⟩ := exists_filtration_setoid_frame d
  have s {y} := hx.scaleFiltrationRay y
  have s' {y} := hx'.scaleFiltrationRay y
  let α := ![(1 : ℝ≥0), 0, 1]
  have hE t y : scaleFiltrationRay (![x, x', x.add x'] t) y = (scaleFiltrationRay x (y * α t)).add (scaleFiltrationRay x' (y * α (t + 1))) := by
    fin_cases t <;> simp +zetaDelta [PartitionFiltrationRays.ray_origin_eq_base, add_zeroFiltration_right, scale_filtration_ray_add]
  refine gaussian_paths_of_coordinate_limits F (fun j ↦ PartitionChainModels.exists_tensor_power_slice_ge (n j) (n' j)) (PartitionChainModels.exists_tensor_power_slice_ge c.e d.e) ?_
    ?_ (fun t ↦ PartitionChainModels.exists_tensor_power_slice_ge (α t • u) (α (t + 1) • v)) (fun t ↦ ?_) ?_ fun b a m ↦ ?_
  rotate_left 3
  simp +zetaDelta [hu.filtrationInnerProd hu hx hx, hv.filtrationInnerProd hv hx' hx', Fin.forall_fin_succ, Fin.sum_univ_add, PartitionChainModels.exists_tensor_power_slice_ge]
  simp only [hE]
  refine Tendsto.congr' (Nat.hyperfilter_le_atTop ?_) (tendsto_of_eventual_mul_comparison (h _ _ _ m (fun _ ↦ s.add s') fun _ ↦ s.add s') fun η hl ↦ Nat.hyperfilter_le_atTop (eventually_disjoint_add_product_compare F hd (fun _ ↦ ⟨(_, _), _⟩) (fun _ ↦ ⟨(_, _), _⟩) m (fun _ ↦ ⟨s, s'⟩) (fun _ ↦ ⟨s, s'⟩) hl))
  filter_upwards [(eventually_ge_atTop _).mono hR, (eventually_ge_atTop _).mono hR'] with j ⟨R⟩ ⟨R'⟩
  choose E h1 h2 using fun t y ↦ R.exists_product_transfer_chain_model R' (hu.scaleFiltrationRay (y * α t).2) (hv.scaleFiltrationRay (y * α (t + 1)).2) s.1.1 s'.1.1
  simp only [smul_glue_fin_families, NNReal.smul_def, smul_smul, ← exp_matrix_pairing_pullback_equiv F ((R.e.prodCongr R'.e).trans (sumInputEquiv _ _))]
  exact (exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ (h1 _ _).up _) (fun i ↦ (h1 _ _).up _) m).trans (exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ (h2 _ _).up _) (fun i ↦ (h2 _ _).up _) m)
  all_goals intro i; unfold PartitionChainModels.exists_tensor_power_slice_ge; cases finSumFinEquiv.symm i
  exacts [c.entropy_drop_pos _, d.entropy_drop_pos _, hn _, hn' _, mul_nonneg (α _).2 (hu.nonneg _), mul_nonneg (α _).2 (hv.nonneg _)]

end Shukta.TensorValuations
