module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Shukta.TensorRestriction.Binary.DigitEncoding
public import Shukta.TensorRestriction.Spectral.GeodesicDistanceSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 1

/-! Provides auxiliary results for parametrized geodesics in tensor metric geometry. -/

@[expose] public section

namespace TensorMetricGeometry.IsGeodesicParameterization
open LiftedFiltration
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

open Set in
lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Icc (0:ℝ) 1) (e : M.IsProportionalSegmentPoint D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  obtain ⟨Y, E, i, m, hY, hi, hm, upper, -⟩ := I.sat h
  specialize hm x v
  specialize upper x v
  let γ := m x v
  set L := D x v
  let f s := E (i z) (γ s)
  have tri := I.upperTriangularBound hY
  have comm := I.comm hY
  have diff u a b : |E u a - E u b| ≤ E a b := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [tri u b a, tri u a b, comm a b]
  have lift p s (hs : s ∈ unitInterval) (hp : M.IsProportionalSegmentPoint D x v s p) :
      f s = D p z := by
    have hz := I.unique_up_to_zero_distance hY (c' := i p) (hm s hs)
      (by simpa [M.IsProportionalSegmentPoint, hi] using hp)
    simpa [f, γ, hz, hi, I.comm h z, abs_nonpos_iff, sub_eq_zero] using diff (i z) (γ s) (i p)
  rw [← lift c r hr e, ← lift x 0, ← lift v 1] <;> simp [M.IsProportionalSegmentPoint, I.self h]
  have bound {a b} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
      |f a - f b| ≤ |a - b| * L := (diff ..).trans (upper a ha b hb)
  rcases (show 0 ≤ L from I.nonneg h ..).eq_or_lt with hd | hd
  · simp [-mem_Icc, ← hd, abs_nonpos_iff, sub_eq_zero] at bound ⊢
    rw [← bound (b := 0) hr, ← bound (b := 1) hr] <;> first | linarith | simp
  have hf : ContinuousOn f unitInterval :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hd.le⟩) fun a ha b hb ↦ by
      rw [Real.dist_eq, Real.dist_eq, mul_comm]
      exact bound ha hb).continuousOn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- A positive quadratic perturbation rules out an interior maximum.
  let F s := f s ^ 2 + (1 - s) * (s * L ^ 2 - f 0 ^ 2) + s * (ε * s - f 1 ^ 2)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩
    (f := F) (by dsimp [F]; fun_prop)
  replace hmax := isMaxOn_iff.1 hmax
  have hFr := hmax r hr
  have hεr := mul_nonneg hε.le (sq_nonneg r)
  rcases ht.1.eq_or_lt with rfl | ht₀
  · linarith
  rcases ht.2.eq_or_lt with rfl | ht₁
  · linarith
  obtain ⟨δ, hδ, hl, hu⟩ : ∃ δ > 0, δ ≤ t ∧ δ ≤ (1 - t) / 2 :=
    ⟨_, lt_min ht₀ (by linarith), min_le_left .., min_le_right ..⟩
  have mem a (ha : a ∈ Icc (-1:ℝ) 2) : t + a * δ ∈ unitInterval := by
    constructor <;> nlinarith [ha.1, ha.2]
  -- Distances from the initial endpoint give the reverse bound on the segment.
  have dist a (ha : a ∈ unitInterval) b (hb : b ∈ unitInterval) : E (γ a) (γ b) = |a - b| * L := by
    apply (upper a ha b hb).antisymm
    have q := diff (i x) (γ a) (γ b)
    rwa [(hm a ha).1, (hm b hb).1, hi, ← sub_mul, abs_mul, abs_of_nonneg hd.le] at q
  have mid := geodesic_midpoint_sq_distance_le hY (γ := fun a ↦ γ (t + a * δ))
    (mul_pos hδ hd) (fun a ha b hb ↦ by
      rw [dist _ (mem a ha) _ (mem b hb), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hδ]
      ring) (i z)
  have hp := hmax _ (mem 1 (by norm_num))
  have hn := hmax _ (mem (-1) (by norm_num))
  simp [F, f, comm (i z)] at hp hn mid
  linarith [mul_pos hε (sq_pos_of_pos hδ)]

end TensorMetricGeometry.IsGeodesicParameterization
