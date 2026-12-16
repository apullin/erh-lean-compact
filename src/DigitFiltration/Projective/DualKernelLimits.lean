module

public import DigitFiltration.Projective.KernelConvolutions
public import Ultraproduct.EquivariantExtensions

/-! Builds actions from eventual subgroup actions and uses ultralimits of shifted kernels to obtain projective pairs. -/

section
@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone ValuedFiltration
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

namespace Top
open RankedSubspaceSystem hiding SubspaceSystemAction
open LinearMap (ker ker_smul)
open DigitRealizationLemmas (coordinate_covector_basis_self_ne_zero)

/-- Packages stagewise shifted embeddings and an equivariant ultralimit used to construct the dual filtrations. -/
structure EquivariantLimitData (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) where
  N : ℕ → RankedSubspaceSystem.{0} K
  c : ∀ n, RankPreservingSubspaceMorphism O.M (N n)
  V' : ∀ n, (N n).F
  transportByMap : ∀ n, IsAsymptoticFiltrationModel (c n) (integratedStepPenalty Q (A p n)) (V' n)
  Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)
  U : LatticeUltralimit (hyperfilter ℕ) N Ω.M
  commutes_with_action : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    let d := U.inducedRankedMorphism c
    d.gradedTarget ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι (d.gradedTarget ι S)
  act_shifted_ultralimit : ∀ g x,
    let shift (y : ℕ → O.M.F) n := (c n).actOnFiltration2 (y n) ⊞₂ V' n
    IsUltrafilterTight (hyperfilter ℕ) (shift x) →
      Ω.a.actOnFiltration2 g (U.filtrationUltralimit (shift x)) =
        U.filtrationUltralimit (shift fun n ↦ O.a.actOnFiltration2 g (x n))

variable {O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} {Q : PrimalDigitRealization O.a}
theorem nonempty_equivariant_limit_data (hQ : Q.HasNonpositivePairingOnFixedTail) : Nonempty (EquivariantLimitData O Q) := by
  classical
  let S n := partitionStabilizer (A p n)
  let a n := O.a.comp (S n).subtype
  have fix n (g : S n) : (a n).actOnFiltration2 g (integratedStepPenalty Q (A p n)) = integratedStepPenalty Q (A p n) := by
    rw [SubspaceSystemAction.filtration_action_comp, act_subspace_convolution hQ]
    exact congrArg (integratedStepPenalty Q) (map_subspace_eq_of_mem_stabilizer g.2)
  choose N c V' b hc using fun n ↦
    exists_equivariant_asymptotic_model O.M (integratedStepPenalty Q (A p n))
      ⟨(a n).toSubspaceSystemAction, (a n).subspaceRank⟩ (fix n)
  have mass n := (c n).totalValuation.trans O.one
  obtain ⟨M, ⟨W⟩⟩ := exists_ranked_system_ultralimit (hyperfilter ℕ) N mass
  obtain ⟨U, cls, -⟩ := W.exists_ultralimit_realization mass
  have hg (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g ∈ S n :=
    Nat.hyperfilter_le_atTop (eventually_mem_initial_span_stabilizer g)
  let bn n : SubspaceSystemAction (S n) (N n) := ⟨(b n).toSubspaceSystemAction, (b n).subspaceRank⟩
  obtain ⟨B, hB⟩ := W.exists_equivariant_group_action mass S hg bn
  refine ⟨⟨N, c, V', fun n ↦ (hc n).1, ⟨M, B, W.totalValuation mass⟩, U, ?_, ?_⟩⟩
  · intro g ι _ T
    change U.inducedValuation _ = (B.hom g).app ι (U.inducedValuation _)
    simp only [cls]
    exact hB g ι _ _ ((hg g).mono fun n hn ↦ ⟨hn, (hc n).2.1 ⟨g, hn⟩ ι T⟩)
  · intro g x shift hx
    let π n : S n := if h : g ∈ S n then ⟨g, h⟩ else 1
    refine (U.action_ultraproduct_filtration (b := ⟨B.toSubspaceSystemAction, B.subspaceRank⟩)
      (φ := fun n ↦ (b n).hom (π n)) (fun n ↦ (b n).subspaceRank (π n)) ?_ hx).trans
      ((U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_congr ?_)
    · intro T
      simpa only [cls] using (hB g Unit T _ ((hg g).mono fun n hn ↦ ⟨hn, by simp [π, hn, bn]⟩)).symm
    · refine (hg g).mono fun n hn ↦ ?_
      change (b n).actOnFiltration2 (π n) ((c n).actOnFiltration2 (x n) ⊞₂ V' n) = _
      rw [show π n = ⟨g, hn⟩ by simp [π, hn],
        RankedSubspaceSystem.SubspaceSystemAction.filtration_action_convolution, (hc n).2.2.1]
      exact congrArg (· ⊞₂ V' n) (ValuedFiltration.ext (funext fun t ↦
        ((hc n).2.1 ⟨g, hn⟩ Unit ((x n).step t)).symm))

namespace EquivariantLimitData
variable (T : EquivariantLimitData O Q)
def d : EquivariantRankMorphism O.a T.Ω.a := ⟨T.U.inducedRankedMorphism T.c, T.commutes_with_action⟩
def low (φ : DigitCovector p) n := (T.c n).actOnFiltration2 (integratedStepPenalty Q (A p n ⊓ ker φ)) ⊞₂ T.V' n
def H φ := T.U.filtrationUltralimit (T.low φ)
theorem map_filtration_eq_ultralimit_images (x : O.M.F) : T.d.actOnFiltration2 x = T.U.filtrationUltralimit fun n ↦ (T.c n).actOnFiltration2 x := T.U.induced_morphism_filtration_eq T.c x
private theorem ultralimit_admissible_stage_image x : IsUltrafilterTight (hyperfilter ℕ) fun n ↦ (T.c n).actOnFiltration2 x :=
  LatticeUltralimit.ultrafilter_bounded_morphism_filtration T.c x
private theorem inner_prod_ultralimit_eq_zero {x y : ∀ n, (T.N n).F} (hx : IsUltrafilterTight (hyperfilter ℕ) x)
    (hy : IsUltrafilterTight (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, conePairing (x n) (y n) = 0) :
    conePairing (T.U.filtrationUltralimit x) (T.U.filtrationUltralimit y) = 0 :=
  tendsto_nhds_unique_of_eventuallyEq ((T.U.subspaceLatticeUltraproduct Unit).ultralimit_extensionality hx hy)
    tendsto_const_nhds (Nat.hyperfilter_le_atTop h)
variable (hQ : Q.HasNonpositivePairingOnFixedTail) {u v : DigitVector p} {φ ψ : DigitCovector p}
include hQ
theorem coordinate_opposite_shifted_kernel (h : φ u ≠ 0) : ∀ᶠ n in atTop, IsOppositeFiltration ((T.c n).actOnFiltration2 (Q.F u)) (T.low φ n) :=
  (eventually_mem_initial_coordinate_span u).mono fun n hn ↦ Top.coordinate_opposite_shifted_kernel hQ (T.transportByMap n) hn h
theorem ultralimit_admissible_shifted_kernel (h : φ ≠ 0) : IsUltrafilterTight (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by simpa [Ne, LinearMap.ext_iff] using h
  refine .tight_of_eventually_fixed_slope_measure (μ := (Q.F u).slopeMeasure.map Neg.neg) (Nat.hyperfilter_le_atTop ((T.coordinate_opposite_shifted_kernel hQ hu).mono fun n hn ↦ ?_))
  rw [hn.slopeMeasure, (T.c n).morphism_filtration_slope_measure]
theorem inner_prod_zero_of_kernel_incidence (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (T.d.actOnFiltration2 (Q.F u)) (T.d.actOnFiltration2 (Q.F v)) = 0 ∧ conePairing (T.d.actOnFiltration2 (Q.F u)) (T.H ψ) = 0 := by
  have ev := ((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono fun n hn ↦
    Top.inner_prod_zero_of_kernel_incidence hQ (T.transportByMap n) hn.1 hn.2 u0 h₀ h₁
  simp only [map_filtration_eq_ultralimit_images]
  exact ⟨inner_prod_ultralimit_eq_zero T (ultralimit_admissible_stage_image T _) (ultralimit_admissible_stage_image T _) (ev.mono fun _ h ↦ h.1),
    inner_prod_ultralimit_eq_zero T (ultralimit_admissible_stage_image T _) (T.ultralimit_admissible_shifted_kernel hQ (by aesop)) (ev.mono fun _ h ↦ h.2)⟩
/-- The coordinate images and limiting shifted kernels form a projective pair. -/
theorem is_projective_pair_of_kernel_limits :
    IsProjectiveDigitRealization T.Ω.a (fun v ↦ T.d.actOnFiltration2 (Q.F v)) T.H := by
  let L := T.U.subspaceLatticeUltraproduct Unit
  let u := e p 0
  let v := e p 1
  let φ := coordinateCovector p 0
  let ψ := coordinateCovector p 1
  have u0 : u ≠ 0 := digit_basis_vector_ne_zero 0
  have hu : ψ u = 0 := by simp [ψ, u]
  have hv : ψ v ≠ 0 := coordinate_covector_basis_self_ne_zero 1
  have pair := T.inner_prod_zero_of_kernel_incidence hQ u0 hu hv
  have kernels (θ : DigitCovector p) (hθ : θ u ≠ 0) :
      conePairing (T.H θ) (T.H ψ) = 0 ∧ T.H θ ⊞₂ T.H ψ =
        L.filtrationUltralimit (fun n ↦
          (T.c n).actOnFiltration2 (integratedStepPenalty Q (A p n ⊓ ker ψ ⊓ ker θ)) ⊞₂ T.V' n) := by
    have ev := ((eventually_mem_initial_coordinate_span u).and (eventually_mem_initial_coordinate_span v)).mono
      fun n hn ↦ Top.kernel_shift_conv_eq_inter hQ (T.transportByMap n) hn.1 hn.2 hθ hu hv
    have ht := T.ultralimit_admissible_shifted_kernel hQ (mt (congrArg (· u)) hθ)
    have hs := T.ultralimit_admissible_shifted_kernel hQ (coordinate_covector_is_finite 1).1
    exact ⟨inner_prod_ultralimit_eq_zero T ht hs (ev.mono fun _ h ↦ h.1),
      (L.filtration_ultralimit_box ht hs).2.symm.trans
        (L.filtration_ultralimit_congr (Nat.hyperfilter_le_atTop (ev.mono fun _ h ↦ h.2)))⟩
  have base := kernels φ (coordinate_covector_basis_self_ne_zero 0)
  -- A vanishing pairing of the images makes the rank morphism preserve this box.
  have mapBox {x y : DigitVector p} {θ : DigitCovector p}
      (x0 : x ≠ 0) (hx : θ x = 0) (hy : θ y ≠ 0) :
      T.d.actOnFiltration2 (Q.F x ⊞₂ Q.F y) =
        T.d.actOnFiltration2 (Q.F x) ⊞₂ T.d.actOnFiltration2 (Q.F y) :=
    map_box_eq_of_pairing_le T.d.toRankPreservingSubspaceMorphism
      ((T.inner_prod_zero_of_kernel_incidence hQ x0 hx hy).1.le.trans
        (coordinate_inner_prod_nonneg Q x0 fun e ↦ hy ((congrArg θ e).trans (map_zero θ))))
  exact {
    vector_equivariant := fun g w hw ↦ by simp [← T.d.filtration_map_commutes_with_action, Q.vector_equivariant g w hw]
    covector_equivariant := fun g θ hθ ↦ by
      refine (T.act_shifted_ultralimit g _ (T.ultralimit_admissible_shifted_kernel hQ hθ.1)).trans
        (L.filtration_ultralimit_congr ?_)
      refine Eventually.mono (Nat.hyperfilter_le_atTop (eventually_mem_initial_span_stabilizer g)) fun n hn ↦ ?_
      simp [low, act_subspace_convolution hQ, map_inf_ker_of_mem_stabilizer hn]
    vector_smul_invariant := fun c w h ↦ by simp [Q.vector_smul_invariant c w h]
    covector_smul_invariant := fun c θ h ↦
      congrArg T.U.filtrationUltralimit (funext fun n ↦ by simp [low, ker_smul θ c h])
    mean := (T.d.toRankPreservingSubspaceMorphism.morphism_filtration_first_moment _).trans Q.mean
    opposite_pairs := by
      rw [T.map_filtration_eq_ultralimit_images]
      exact L.opposite_ultraproduct_of_eventually (ultralimit_admissible_stage_image T _)
        (T.ultralimit_admissible_shifted_kernel hQ (coordinate_covector_is_finite 0).1)
        (Nat.hyperfilter_le_atTop (T.coordinate_opposite_shifted_kernel hQ (by simp)))
    basis_vector_pairing_zero := pair.1
    basis_vector_dual_pairing_zero := pair.2
    basis_dual_pairing_zero := base.1
    vector_basis_shear_box := by
      rw [← mapBox (θ := coordinateCovector p 1 - coordinateCovector p 0)
        (fun h ↦ by simpa using congrArg (coordinateCovector p 0) h) (by simp) (by simp),
        ← mapBox u0 hu hv, Q.vector_basis_shear_box]
    dual_basis_shear_box := by
      have k : ker ψ ⊓ ker (φ + ψ) = ker ψ ⊓ ker φ := by
        ext z
        simp +contextual
      rw [(kernels (φ + ψ) (by simp [φ, ψ, u])).2, base.2]
      simp only [inf_assoc, k] }
end EquivariantLimitData
end Top

open ProjectiveDigitRealization _root_.Shukta.DigitFiltrations.Top

theorem PrimalDigitRealization.exists_extend_lines_to_projective_pair (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (Q : PrimalDigitRealization O.a) (hQ : Q.HasNonpositivePairingOnFixedTail) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (P : ProjectiveDigitRealization O'.a),
      (∀ v ≠ 0, P.F v = d.actOnFiltration2 (Q.F v)) ∧
      ∀ G : ProjectiveDigitRealization O.a, Q.IsParallelCompatible G → ∃ G' : ProjectiveDigitRealization O'.a, d.RelatesRealizations G G' ∧ AreCompatibleRealizations G' P := by
  obtain ⟨T⟩ := nonempty_equivariant_limit_data (O := O) hQ
  let d := T.d
  refine ⟨T.Ω, d, (T.is_projective_pair_of_kernel_limits hQ).linearProductPullback, fun _ _ ↦ rfl, fun G hG ↦ ?_⟩
  have lines := line_compatible_of_lifted_relation hG
  have ho := G.opposite_pairs
  have supported := supported_conv_compatible_of_basis hQ ho lines
  have stage i n := shift_preserves_opposite_compatibility (T.transportByMap n) ho
    (supported (Finset.range n))
    (x := integratedStepPenalty Q (A p n ⊓ LinearMap.ker (coordinateCovector p i)))
    (by rw [supported_inf_coord_ker]; exact supported _)
  have o := T.U.opposite_ultraproduct_morphism_eventually T.c (.of_forall fun n ↦ (stage 0 n).1)
  have split i : IsSplitAlongFiltration (T.d.actOnFiltration2 (G.f 0)) (T.d.actOnFiltration2 (G.h 0))
      (T.H (coordinateCovector p i)) := by
    rw [T.map_filtration_eq_ultralimit_images, T.map_filtration_eq_ultralimit_images]
    exact AtomlessApproximation.compatible_filtration_ultralimit (T.U.subspaceLatticeUltraproduct Unit)
      (T.ultralimit_admissible_stage_image _) (T.ultralimit_admissible_stage_image _)
      (T.ultralimit_admissible_shifted_kernel hQ (coordinate_covector_is_finite i).1)
      (fun n ↦ (stage i n).1) fun n ↦ (stage i n).2
  have parallel i := (map_parallel_and_pairing_eq _ o (lines i)).1
  exact ⟨G.map d o, ⟨rfl, rfl⟩, AreCompatibleRealizations.symm ⟨parallel 0, split 0, parallel 1, split 1⟩⟩
end Shukta.DigitFiltrations
end
end
end
