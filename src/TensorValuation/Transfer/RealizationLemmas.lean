module

public import TensorValuation.Transfer.ProductCoordinateModels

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
  have hP : ∀ j, IsSupportedValidFiltration I (x j) := fun j ↦ ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, firstChainCoordinates, ξ₁, h₀, h₁⟩ := exists_common_partition_chain (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j ↦ bif j then ξ₁ else firstChainCoordinates
  have hL : ∀ j, c.IsAdmissibleReindexing (x j) (ξ j) := fun j ↦ by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := exists_filtration_setoid_frame c
  refine gaussian_paths_of_coordinate_limits F n c.e c.entropy_drop_pos hn ξ (fun j ↦ (hL j).nonneg)
    (fun j j' ↦ ((hL j).filtrationInnerProd (hL j') (hP j) (hP j')).symm) fun b a m ↦ ?_
  refine (h I _ _ m (fun _ ↦ (hP _).scaleFiltrationRay _) fun _ ↦ (hP _).scaleFiltrationRay _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, HasRealizationCorrespondence ((filtrationTransfer I j (scaleFiltrationRay (x p.1) p.2.1)).up s)
      (((productAlphabetTransfer (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).pullbackTensorValuation R.e) :=
    fun p ↦ (R.eq_of_matching_invariants ((hL p.1).scaleFiltrationRay p.2.1.2) ((hP p.1).scaleFiltrationRay _).1.1).up
  exact (exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ hS (b k) _) (fun i ↦ hS (a i) _) m).trans
    (exp_matrix_pairing_pullback_equiv F R.e 1 1 _ _ m)

open IndexedPartitionFiltration Sum in
theorem IsFiltrationTransferLimit.add (I I' : Finset BinaryIndex) x x' (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I' x')
    (hd : Disjoint I I') :
    HasGaussianRayModel r (fun j ↦ scaleFiltrationRay (![x, x', x.add x'] j)) (fun j ↦ scaleFiltrationRay (![x, x', x.add x'] j))
      !![filtrationInnerProd I x x, 0, filtrationInnerProd I x x;
        0, filtrationInnerProd I' x' x', filtrationInnerProd I' x' x';
        filtrationInnerProd I x x, filtrationInnerProd I' x' x',
        filtrationInnerProd I x x + filtrationInnerProd I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_common_partition_chain hx hx hx.chain_compatible_self_of_supported
  obtain ⟨c', scaleFactorAlt, -, hRatePos, -⟩ := exists_common_partition_chain hx' hx' hx'.chain_compatible_self_of_supported
  obtain ⟨n, hR, hn⟩ := exists_filtration_setoid_frame c
  obtain ⟨n', hR', hn'⟩ := exists_filtration_setoid_frame c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, scaleFiltrationRay z 0 = inducedConstruction := fun _ ↦ ite_eq_left le_rfl
  have hPairingEstimate : ∀ t y, scaleFiltrationRay (![x, x', x.add x'] t) y =
      (scaleFiltrationRay x (y * α t)).add (scaleFiltrationRay x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, add_zeroFiltration_right, scale_filtration_ray_add]
  refine gaussian_paths_of_coordinate_limits F (fun j ↦ PartitionChainModels.exists_tensor_power_slice_ge (n j) (n' j)) (PartitionChainModels.exists_tensor_power_slice_ge c.e c'.e) (fun i ↦ ?_)
    (fun i ↦ ?_) (fun t ↦ PartitionChainModels.exists_tensor_power_slice_ge (α t • ξ) (α' t • scaleFactorAlt)) (fun t i ↦ ?_) (fun t t' ↦ ?_)
    fun b a m ↦ ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [glue_fin_families_apply, elim_inl, elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.entropy_drop_pos p
  · exact c'.entropy_drop_pos p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (hRatePos.nonneg p)
  · rw [sum_fin_add_split, hξ.filtrationInnerProd hξ hx hx, hRatePos.filtrationInnerProd hRatePos hx' hx']
    simp only [glue_fin_families_apply, elim_inl, elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [hPairingEstimate]
  refine tendsto_of_eventual_mul_comparison (h (I ∪ I') _ _ m (fun _ ↦ (hx.scaleFiltrationRay _).add (hx'.scaleFiltrationRay _))
    fun _ ↦ (hx.scaleFiltrationRay _).add (hx'.scaleFiltrationRay _)) fun η hη ↦ ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_disjoint_add_product_compare F hd
    (fun k ↦ ⟨(scaleFiltrationRay x ((b k).2.1 * α (b k).1), scaleFiltrationRay x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i ↦ ⟨(scaleFiltrationRay x ((a i).2.1 * α (a i).1), scaleFiltrationRay x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ ↦ ⟨hx.scaleFiltrationRay _, hx'.scaleFiltrationRay _⟩) (fun _ ↦ ⟨hx.scaleFiltrationRay _, hx'.scaleFiltrationRay _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, HasRealizationCorrespondence (((filtrationTransfer I j (scaleFiltrationRay x (p.2.1 * α p.1))).mul
      (filtrationTransfer I' j (scaleFiltrationRay x' (p.2.1 * α' p.1)))).up s) e ∧ HasRealizationCorrespondence e (((productAlphabetTransfer (PartitionChainModels.exists_tensor_power_slice_ge (n j) (n' j)) j
      ((p.2.1 : ℝ) • PartitionChainModels.exists_tensor_power_slice_ge (α p.1 • ξ) (α' p.1 • scaleFactorAlt))).up s).pullbackTensorValuation
      ((R.e.prodCongr R'.e).trans (sumInputEquiv (n j) (n' j)))) := fun p s ↦ by
    rw [smul_glue_fin_families, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.exists_product_transfer_chain_model R' (hξ.scaleFiltrationRay (mul_nonneg p.2.1.2 (hα p.1).1))
      (hRatePos.scaleFiltrationRay (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.scaleFiltrationRay _).1.1 (hx'.scaleFiltrationRay _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE hPointwiseCompatibility using hS
  have hQ := (exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ hE (b k) (-(b k).2.2))
    (fun i ↦ hE (a i) (a i).2.2) m).trans
    ((exp_matrix_pairing_eq_of_convex_equiv F one_pos (fun k ↦ hPointwiseCompatibility (b k) _) (fun i ↦ hPointwiseCompatibility (a i) _) m).trans
      (exp_matrix_pairing_pullback_equiv F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end Shukta.TensorValuations
