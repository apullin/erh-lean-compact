module

public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Projective.SlicesAndFlats
public import Filtration.Valued.OppositePairings
import Filtration.Partition.EntropyInputs
public import PolynomialFiltration.GradedSaturation

/-! Expands projective fiber convolution for bounded measurable digit weights by approximation with disjoint simple weights and introduces flat digit windows. -/

section
@[expose] public section
noncomputable section

open scoped NNReal

namespace Shukta.DigitFiltrations.ProjectiveDigit

open Filter MetricCone

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ g2 : ℝ → ℝ≥0}

/-- This constructs the fiber output from its normalized base and directional coefficients. -/
def fiberField (γ : ℝ → ℝ≥0) : M.F := field B (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ

/-- This selects the projective output direction at each coordinate using the normalized weight there. -/
def fiberDirection (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := uniformLimitMap N (γ μ / μ.toNNReal) s

theorem admissible_field_of_agree_on_support (hg : IsDigitWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = g2 μ) :
    IsAdmissiblePartitionPair (fiberDirection N s g2) (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ := by
  refine ⟨(zero_lipschitz_base_coefficient N).isDigitWeight_hom hg,
    fun t ↦ (zero_lipschitz_direction_coefficient N s t).isDigitWeight_hom hg, fun t μ hm ↦ ?_⟩
  obtain ⟨h0, ht⟩ := direction_of_hom_residual_ne_zero N s t hm
  simpa only [fiberDirection, ← h μ h0] using ht

theorem admissible_fiber_field (hγ : IsDigitWeight p γ) : IsAdmissiblePartitionPair (fiberDirection N s γ) (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ := admissible_field_of_agree_on_support N s hγ fun _ _ ↦ rfl

/-- Disjoint weights split the fiber field even in the presence of an orthogonal perturbation. -/
theorem fiber_field_add_of_disjoint (hg : IsDigitWeight p γ) (hg2 : IsDigitWeight p g2) (h0 : ∀ μ, γ μ * g2 μ = 0)
    {y : M.F} (hy : B.IsDigitOrthogonal y) :
    fiberField B N s (γ + g2) ⊞₂ y = fiberField B N s γ ⊞₂ (fiberField B N s g2 ⊞₂ y) := by
  have h1 := admissible_field_of_agree_on_support N s hg (g2 := γ + g2) fun μ hm ↦
    by simp [(mul_eq_zero.mp (h0 μ)).resolve_left hm]
  have h2 := admissible_field_of_agree_on_support N s hg2 (g2 := γ + g2) fun μ hm ↦
    by simp [(mul_eq_zero.mp (h0 μ)).resolve_right hm]
  have e : fiberField B N s (γ + g2) = fiberField B N s γ ⊞₂ fiberField B N s g2 := by
    simp only [fiberField, ← h1.field_add_weights_eq_box B h2, (zero_lipschitz_base_coefficient N).hom_add_of_pointwise_disjoint h0]
    congr 1
    exact funext fun t ↦ (zero_lipschitz_direction_coefficient N s t).hom_add_of_pointwise_disjoint h0
  rw [e]
  exact oppositeFamilyFlat.box_assoc_on_compatible_points (h1.stepBoxUnion_mem_sublattice B)
    (oppositeFamilyFlat.pairCompatibility (h2.stepBoxUnion_mem_sublattice B))
    (field_pairs_compatible_of_orthogonal hy _)

/-- A weight proportional to a coordinate indicator yields an explicit fiber field with one plane term and one residual line term. -/
theorem fiber_field_smul_coordinate_indicator {I : Set ℝ} (hg : IsDigitWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    fiberField B N s (ω • γ) = baseTower N ω • V B γ ⊞₂ uniformLimitScore N ω • windowLogLinearForm B γ (uniformLimitMap N ω s) := by
  subst hI
  have hd t := hom_smul_indicator_coordinate _ (zero_lipschitz_direction_coefficient N s t).zero ω I
  rw [fiberField, (admissible_fiber_field N s (hg.smul ω)).field_eq_plane_box_line_of_support B (s := uniformLimitMap N ω s) ?_]
  · simp [hom_smul_indicator_coordinate _ (zero_lipschitz_base_coefficient N).zero, hd,
      scaledMidpointDistance, span_configuration_smul B hg, windowLogLinearForm, B.vector_smul_invariant hg, projective_vector_ne_zero]
  · intro u hu μ _
    simp [hd, scaledMidpointDistance, hu.symm]

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.IsDigitOrthogonal (y v))

/-- The fiber of the perturbed projective lines equals the convolution of the coefficient field with the fiber of the perturbations. -/
def HasFiberFieldExpansion (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  realPlaceFourierKernel p N (fun v => windowLogLinearForm B γ v ⊞₂ y v) s = fiberField B N s γ ⊞₂ realPlaceFourierKernel p N y s

include hy

/-- The fiber field expansion extends across addition of a scaled coordinate indicator disjoint from a weight with an existing expansion. -/
theorem HasFiberFieldExpansion.fiber_expansion_add_disjoint_indicator {I : Set ℝ} (hg : IsDigitWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hg2 : IsDigitWeight p g2) (h0 : ∀ μ, g2 μ * γ μ = 0) (h : HasFiberFieldExpansion B N s y g2) : HasFiberFieldExpansion B N s y (ω • γ + g2) := by
  have hw := hg.smul ω
  have hd μ : (ω • γ) μ * g2 μ = 0 := by simp [mul_assoc, mul_comm (γ μ), h0 μ]
  let u v := windowLogLinearForm B g2 v ⊞₂ y v
  let z v := ω • projectivePointFiltration B γ v ⊞₂ u v
  let f w := realPlaceFourierKernel (M := M) p N w s
  have hn := plane_filtrations_are_opposite B hg
  have hp c v := (compatible_plane_pair B hg hg v).1.smul c
  have hu v hv :=
    (projective_nonneg_of_disjoint_weights hg2 hg h0 v).box (projective_nonneg_of_digit_orthogonal hg (hy v hv))
  have hc v hv := (hu v hv).compatible_plane_pair hg
  have hs (c : NNReal) v := congrArg (c • ·) (point_box_half_plane_eq_components B hg v).1
  simp only [smul_box_distrib, smul_smul, mul_one_div] at hs
  have hf v (hv : v ∈ N) : windowLogLinearForm B (ω • γ + g2) v ⊞₂ y v = z v ⊞₂ (ω / 2) • V B γ := by
    have hl {w} (h : IsDigitWeight p w) :=
      (field_pairs_are_opposite B (fun _ ↦ v)).stepBoxUnion_mem_sublattice
        (Or.inr ⟨w, v, h, fun _ _ ↦ rfl, rfl⟩)
    rw [← box_smul_opposite_right_comm hn (hp ω v) (hc v hv), hs]
    simp only [windowLogLinearForm, B.F_add_weight_eq_box hw hg2 (projective_vector_ne_zero v),
      ← B.vector_smul_invariant hg ω (projective_vector_ne_zero v)]
    exact oppositeFamilyFlat.box_assoc_on_compatible_points (hl hw) (oppositeFamilyFlat.pairCompatibility (hl hg2))
      (field_pairs_compatible_of_orthogonal (hy v hv) _)
  let E := primePointEmbedding (K := PrimeFieldClosure p) p
  have hshift := projective_conv_box_smul_common p (N.map E) (z ∘ Function.invFun E) (E s) hn
    (Finset.forall_mem_map.2 fun a ha ↦ by
      simpa [E] using hn.is_split_along_iff_flat_locus.mpr ((hp ω a).box hn (hc a ha))) (fun _ ↦ ω / 2)
  simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul] at hshift
  change f (fun v ↦ z v ⊞₂ (ω / 2) • V B γ) = f z ⊞₂ _ at hshift
  have hm := conv_smul_line_box_eq p (total_valuation_eq_one B) (is_projective_family hg hI) N
    (u ∘ Function.invFun E) (fun v hv ↦ by simpa [E] using (hu v hv).midpoint_family_compatible hg)
    (fun _ ↦ ω) (fun _ ↦ ω) (fun _ _ ↦ rfl) s
  simp only [Function.comp_apply, E, invFun_prime_field_point_apply] at hm
  change f z = _ ⊞₂ f u at hm
  change f u = _ ⊞₂ f y at h
  change f _ = _
  rw [show f _ = f _ from fiber_congr_on_finset N s hf, hshift, hm,
    fiber_field_add_of_disjoint B N s hw hg2 hd (B.is_fiber_cone_digit_orthogonal.fib N y s hy),
    ← h, fiber_field_smul_coordinate_indicator B N s hg hI ω, ← hs,
    cone_box_comm (baseTower N ω • V B γ), (FlatLocus.box_smul_opposite_cancel hn (hp _ _) _ _).1,
    ← box_smul_opposite_right_comm hn (hp _ _) (fiber_compatible_of_entries N s hn hc),
    baseTower, tsub_div, add_tsub_cancel_of_le (div_le_div_of_nonneg_right (residual_le_card_mul_weight N ω) (by positivity)), mul_div_assoc]

omit hy [Fact p.Prime] in
/-- A digit weight on the prime interval admits a finite measurable integer quantization after division by the coordinate, with uniform error bounded by mesh times prime. -/
theorem exists_quantized_digit_weight (hγ : IsDigitWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have := hγ.1.coe_nnreal_real
  refine ⟨fun μ ↦ ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    by fun_prop, fun μ hm ↦ ?_⟩
  have hp : 0 < (δ : ℝ) * μ := mul_pos hδ (zero_lt_one.trans_le hm.1)
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · gcongr
    · exact NNReal.coe_le_coe.mpr (hC ⟨μ, hm, rfl⟩)
    · exact le_mul_of_one_le_right (by positivity) hm.1
  · rw [mul_assoc, natCast_floor_eq_intCast_floor (by positivity), abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hp)]
    exact (Int.sub_floor_div_mul_lt _ hp).le.trans (mul_le_mul_of_nonneg_left hm.2.le (by positivity))

/-- Every digit weight has the fiber field expansion when all perturbations are digit orthogonal. -/
theorem has_fiber_field_expansion (hg : IsDigitWeight p γ) : HasFiberFieldExpansion B N s y γ := by
  let F w := realPlaceFourierKernel p N (fun v ↦ windowLogLinearForm B w v ⊞₂ y v) s
  let G w := fiberField B N s w ⊞₂ realPlaceFourierKernel p N y s
  change F γ = G γ
  refine eq_of_forall_dist_le fun ε he ↦ ?_
  let R := √(B.m.real Set.univ)
  obtain ⟨d, hd, hb⟩ := exists_pos_mul_lt he (((3 : ℝ) + Fintype.card (OnePoint (ZMod p))) * N.card * p * R)
  let δ := d.toNNReal
  obtain ⟨κ, n, hκ, hk⟩ := exists_quantized_digit_weight hg (δ := δ) (Real.toNNReal_pos.mpr hd)
  let w n μ := if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
  have simple n : IsDigitWeight p (w n) ∧ F (w n) = G (w n) := by
    induction n with
    | zero =>
      have hw : w 0 = 0 := by funext μ; simp [w]
      have hz v := F_eq_zero_of_eq_zero_on_interval B (show IsDigitWeight p 0 from .const 0)
        (projective_vector_ne_zero v) fun _ _ ↦ rfl
      have e : fiberField B N s 0 = 0 := by
        simpa [(zero_lipschitz_base_coefficient N).zero, residual_zero_weight, zero_smul_cone_point, box_zero_right] using
          fiber_field_smul_coordinate_indicator B N s (IsDigitWeight.const 0) (Set.indicator_empty _).symm 0
      exact hw ▸ ⟨.const 0, by simp [F, G, windowLogLinearForm, hz, e]⟩
    | succ n ih =>
      let I := κ ⁻¹' {n}
      have e : w (n + 1) = ((n : NNReal) * δ) • I.indicator Real.toNNReal + w n := by
        funext μ
        simp only [w, Nat.lt_succ_iff_lt_or_eq]
        by_cases hm : κ μ = n <;> simp [I, hm]
      have hi := IsDigitWeight.identityHom.nonneg_memLp_indicator (p := p) (hκ (measurableSet_singleton n))
      rw [e]
      exact ⟨(hi.smul _).add ih.1,
        HasFiberFieldExpansion.fiber_expansion_add_disjoint_indicator B N s hy hi rfl _ ih.1
          (fun μ ↦ by by_cases hm : κ μ = n <;> simp [w, hm]) ih.2⟩
  obtain ⟨hw, hf⟩ := simple n
  have h μ (hm : μ ∈ Set.Ico 1 (p : ℝ)) : |(γ μ : ℝ) - w n μ| ≤ δ * p := by
    obtain ⟨hl, hb⟩ := hk μ hm
    simpa [w, hl, Real.coe_toNNReal _ (zero_le_one.trans hm.1)] using hb
  have db (a b c : M.F) : dist (a ⊞₂ c) (b ⊞₂ c) ≤ dist a b := by
    simpa using dist_box_le_sum_dist a c b c
  have hl : dist (F γ) (F (w n)) ≤ N.card * (δ * p * R) :=
    (dist_fiber_le_sum_dist N s).trans (by
      simpa only [nsmul_eq_mul] using N.sum_le_card_nsmul _ _ fun v _ ↦
        (db _ _ _).trans (realization_dist_le_inf_stat B hg hw (projective_vector_ne_zero v) (by positivity) h))
  have key f (hf : IsZeroLipschitz N.card f) μ (hm : μ ∈ Set.Ico 1 (p : ℝ)) :
      |(hom f γ μ : ℝ) - hom f (w n) μ| ≤ N.card * (δ * p) :=
    (hf.abs_sub_hom_le (zero_lt_one.trans_le hm.1)).trans
      (by simpa using mul_le_mul_of_nonneg_left (h μ hm) (Nat.cast_nonneg _))
  have hr : dist (G γ) (G (w n)) ≤ _ :=
    (db _ _ _).trans ((admissible_fiber_field N s hg).dist_field_le_uniform_weight_error B
      (admissible_fiber_field N s hw) (by positivity) (key _ (zero_lipschitz_base_coefficient N))
      fun t ↦ key _ (zero_lipschitz_direction_coefficient N s t))
  rw [← hf] at hr
  refine (dist_triangle_right ..).trans ((add_le_add hl hr).trans_eq ?_ |>.trans hb.le)
  dsimp only [δ]
  rw [Real.coe_toNNReal _ hd.le]
  ring

omit hy in
theorem fiber_projective_lines_eq_field (hγ : IsDigitWeight p γ) : realPlaceFourierKernel p N (windowLogLinearForm B γ) s = fiberField B N s γ := by
  simpa only [HasFiberFieldExpansion, box_zero_right, fiber_zero_family] using
    has_fiber_field_expansion B N s (y := fun _ ↦ 0) (fun _ _ ↦ B.is_fiber_cone_digit_orthogonal.cone.zero) hγ

omit hy in
theorem exists_measure_of_antitone_slices {d d' : DigitVector p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : DigitFiltrationModel p M, B'.m = B.m ∧
    (∀ y, B.IsDigitOrthogonal y → B'.IsDigitOrthogonal y) ∧ ∀ γ, IsDigitWeight p γ → ∀ v, B.F γ (projectiveLineVector p d d' v) = windowLogLinearForm B' γ v := by
  obtain ⟨φ, hf, hφ⟩ := exists_finite_biorthogonal_covectors ![d, d'] hd
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame _ φ hf hφ
  let C : DigitFiltrationModel p M :=
    { B with
      φ := B.φ.comp (B.a.hom g)
      subspaceRank := fun ι _ S => (B.subspaceRank ι _).trans (B.a.subspaceRank g ι S) }
  have hF γ {v} (hv : v ≠ 0) : C.F γ v = B.F γ (g.1 v) := by
    unfold DigitFiltrationModel.F
    split_ifs with h
    · exact congrArg (mapDigitModel B) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).vector_equivariant g v hv)
    · rfl
  refine ⟨C, rfl, fun y hy v ψ hψ hv ↦ ?_, fun γ _ v ↦ ?_⟩
  · have hH : C.H 1 ψ = B.H 1 (contragredientAction g ψ) := by
      unfold DigitFiltrationModel.H
      split_ifs with h
      · exact congrArg (mapDigitModel B) ((B.B.filtrationEntropyProfile ⟨1, h⟩).covector_equivariant g ψ hψ)
      · rfl
    rw [hF 1 (fun h ↦ hv (by rw [h, map_zero])), hH]
    exact hy _ _ (hψ.contragredientAction g) (by simpa using hv)
  · have h0 : g.1 (e p 0) = d := (hg 0).1
    have h1 : g.1 (e p 1) = d' := (hg 1).1
    change _ = C.F γ (projectiveDigitVector v)
    rw [hF γ (projective_vector_ne_zero v)]
    congr 1
    cases v <;> simp [projectiveDigitVector, projectiveLineVector, h0, h1]

end Shukta.DigitFiltrations.ProjectiveDigit

namespace Shukta.DigitFiltrations

set_option linter.unusedSectionVars false

open MeasureTheory MetricCone Real Set NNReal
open intervalIntegral hiding integral_indicator

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

/-- This gives the upper endpoint of the digit window at the specified width and scale. -/
def windowUpperEndpoint (η l : ℝ) : ℝ := l * (1 + η / 2)

/-- This is the logarithm of the ratio of the window's upper and lower scaling factors. -/
def windowLogWidth (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def truncateAtLevel (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (windowUpperEndpoint η l)

def thetaSeries (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

/-- This is the upper endpoint of the digit window viewed as a nonnegative real. -/
def windowUpperNNReal (η l : ℝ) : ℝ≥0 := (windowUpperEndpoint η l).toNNReal

/-- This nonnegative tent function is the positive part of the minimum of two affine distances from the window endpoints. -/
def windowBump (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (windowUpperEndpoint η l - μ) (2 * μ - 2 * lo η l)).toNNReal

/-- This is the nonnegative indicator of the open digit window. -/
def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (truncateAtLevel η l).indicator 1

structure FlatLocus (p : ℕ) (η l : ℝ) : Prop where
  seven_le_prime : 7 ≤ p
  width_pos : 0 < η
  width_lt_one_quarter : η < 1 / 4
  one_le_window_lower : 1 ≤ lo η l
  hip : windowUpperEndpoint η l ≤ p

/-- The digit window constraints imply that its central scale is at least one. -/
theorem FlatLocus.scale_at_least_one {p : ℕ} {η l : ℝ} (h : FlatLocus p η l) : 1 ≤ l := by
  cases h
  unfold lo at *
  nlinarith


variable {p : ℕ} [Fact p.Prime]

private theorem FlatLocus.lower_endpoint_pos_and_le_upper {η l : ℝ} (h : FlatLocus p η l) : 0 < lo η l ∧ lo η l ≤ windowUpperEndpoint η l := by
  cases h
  unfold lo windowUpperEndpoint at *
  constructor <;> nlinarith

theorem isDigitWeight_windowIndicator (η l : ℝ) : IsDigitWeight p (windowIndicator η l) := (IsDigitWeight.const 1).nonneg_memLp_indicator measurableSet_Ioo

theorem isDigitWeight_windowBump (η l : ℝ) : IsDigitWeight p (windowBump η l) := by
  have h : Continuous (windowBump η l) := by fun_prop [windowBump]
  exact ⟨h.measurable, (isCompact_Icc.bddAbove_image h.continuousOn).mono
    (image_mono Ico_subset_Icc_self)⟩

private theorem integral_window_log_measure_eq {η l : ℝ} (h : FlatLocus p η l) (f : ℝ → ℝ) :
    ∫ μ, (truncateAtLevel η l).indicator f μ ∂logDigitMeasure p = ∫ μ in lo η l..windowUpperEndpoint η l, μ⁻¹ * f μ := by
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  erw [truncateAtLevel, integral_indicator measurableSet_Ioo,
    logDigitMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (by simp) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (show Ioo _ _ ⊆ Ico 1 (p : ℝ) from
      fun _ hx ↦ ⟨h.one_le_window_lower.trans hx.1.le, hx.2.trans_le h.hip⟩),
    integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.trans hx.1).le)]

/-- The zeroth, first, and second window moments under the logarithmic measure have explicit endpoint formulas. -/
theorem FlatLocus.integrals_window_indicator_moments {η l : ℝ} (h : FlatLocus p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = windowLogWidth η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = windowUpperEndpoint η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = (windowUpperEndpoint η l ^ 2 - lo η l ^ 2) / 2 := by
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  have hw (f : ℝ → ℝ) : (fun x ↦ f x * windowIndicator η l x) =
      (truncateAtLevel η l).indicator f := by
    ext
    simp [windowIndicator, indicator, apply_ite toReal]
  refine ⟨?_, ?_, ?_⟩
  · have e := integral_window_log_measure_eq h 1
    simp [← hw, integral_inv_of_pos ha (ha.trans_le hab)] at e
    rw [e, lo, windowUpperEndpoint, mul_div_mul_left _ _ (by linarith [h.scale_at_least_one])]
    rfl
  erw [hw id, integral_window_log_measure_eq h, ← integral_one]
  swap
  rw [hw (· ^ 2), integral_window_log_measure_eq h, ← integral_id]
  all_goals
    apply integral_congr
    intro x hx
    have := ha.trans_le (uIcc_of_le hab ▸ hx).1
    dsimp
    field_simp

/-- The bump is at most half the width times the scale and is positive exactly inside the open window. -/
theorem FlatLocus.bump_le_and_pos_iff_mem {η l : ℝ} (h : FlatLocus p η l) (μ : ℝ) :
    (windowBump η l μ : ℝ) ≤ η * l / 2 ∧ (0 < windowBump η l μ ↔ μ ∈ truncateAtLevel η l) := by
  have := mul_pos h.width_pos (zero_lt_one.trans_le h.scale_at_least_one)
  simp [windowBump, truncateAtLevel, toNNReal_pos, lo, windowUpperEndpoint]
  grind

/-- The logarithmic width lies between half the width parameter and the parameter itself, and its exponential is at most one plus that parameter. -/
theorem FlatLocus.window_log_width_bounds {η l : ℝ} (h : FlatLocus p η l) : η / 2 ≤ windowLogWidth η ∧ windowLogWidth η ≤ η ∧ Real.exp
    (windowLogWidth η) ≤ 1 + η := by
  cases h
  have hd : 0 < 1 - η / 4 := by linarith
  have hx := div_pos (show 0 < 1 + η / 2 by positivity) hd
  have hu := (div_le_iff₀ hd).2 (show 1 + η / 2 ≤ (1 + η) * _ by nlinarith)
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos hx),
    (log_le_sub_one_of_pos hx).trans (by linarith), (exp_log hx).le.trans hu⟩
  field_simp
  nlinarith

/-- The squared positive shortfall from the scaled window bump has logarithmic integral at most the squared scale divided by the multiplier. -/
theorem FlatLocus.integral_bump_shortfall_sq_le {η l : ℝ} (h : FlatLocus p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in truncateAtLevel η l, (max (l - ρ * windowBump η l μ) 0) ^ 2 ∂logDigitMeasure p ≤ l ^ 2 / ρ := by
  have hl := h.scale_at_least_one
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  set a := lo η l
  set b := windowUpperEndpoint η l
  let c := 2 * ρ / l
  erw [← integral_indicator measurableSet_Ioo, integral_window_log_measure_eq h]
  -- Bound the squared shortfall by one exponential from each endpoint.
  trans ∫ x in a..b, a⁻¹ * l ^ 2 * (exp (2 * c * a - 2 * c * x) + exp (c * x - c * b))
  · apply integral_mono_on hab
    · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop (disch := grind) [windowBump])
    · exact Continuous.intervalIntegrable (by fun_prop) ..
    rintro x ⟨hx, -⟩
    rw [mul_assoc]
    gcongr
    set t := (windowBump η l x).toReal
    trans (l * exp (-(c * t) / 2)) ^ 2
    · gcongr
      apply max_le _ (by positivity)
      have := add_one_le_exp (-(c * t) / 2)
      unfold c at this ⊢
      field_simp at this ⊢
      linarith
    rw [mul_pow, ← exp_nat_mul]
    gcongr
    apply le_trans _ (max_le_add_of_nonneg (by positivity) (by positivity))
    rw [← exp_monotone.map_max, exp_le_exp]
    simp (disch := positivity) [t, windowBump, mul_max_of_nonneg, mul_min_of_nonneg]
    grind
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · simp (disch := positivity)
      trans a⁻¹ * l ^ 2 * (c⁻¹ * 2⁻¹ * 1 + c⁻¹ * 1)
      · gcongr <;> (simp; positivity)
      unfold c
      field_simp
      unfold a lo
      nlinarith [h.width_lt_one_quarter]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) ..

open ProjectiveDigit
open ProjectiveDigit.IsAdmissiblePartitionPair hiding scaledMidpointDistance

namespace DigitFiltrationModel

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {d d' : DigitVector p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)

include hd hγ

/-- Compatible perturbations pass through the weighted projective fiber as convolution with their own fiber. -/
theorem fiber_line_box_eq_box_fibers (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.IsDigitOrthogonal (y v)) (s) :
    realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v) ⊞₂ y v) s = realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s
        ⊞₂ realPlaceFourierKernel p N y s ∧
    conePairing (realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s) (realPlaceFourierKernel p N y s) = 0 := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, horth, hF⟩
  have hy' v hv := horth _ (hy v hv)
  simp [*]
  rw [fiber_projective_lines_eq_field B' N s hγ, cone_pairing_comm]
  exact ⟨has_fiber_field_expansion B' N s hy' hγ,
    pairing_field_eq_zero_of_orthogonal B' (admissible_fiber_field _ _ hγ)
      (B'.is_fiber_cone_digit_orthogonal.fib N y s hy')⟩

/-- The projective fiber of a sum of disjoint digit weights is the convolution of the two corresponding fibers. -/
theorem fiber_projective_add_of_disjoint {γ' : ℝ → ℝ≥0} (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    realPlaceFourierKernel p N (fun v => B.F (γ + γ') (projectiveLineVector p d d' v)) s =
      realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s ⊞₂ realPlaceFourierKernel p N
          (fun v => B.F γ' (projectiveLineVector p d d' v)) s := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
  have := hγ.add hγ'
  simp [fiber_projective_lines_eq_field, *]
  simpa only [box_zero_right] using
    fiber_field_add_of_disjoint B' N s hγ hγ' h0 B'.is_fiber_cone_digit_orthogonal.cone.zero

/-- In the specified pointwise range the fiber splits into a residual line at its coordinate and a support-weighted line at any other coordinate. -/
theorem fiber_eq_two_lines_of_weight_range (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (projectiveLineVector p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (projectiveLineVector p d d' t) := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
  have ha := admissible_fiber_field N s hγ
  have hk := (hγ.smul N.card).subtractProfiles measurable_real_toNNReal
  have hi := IsDigitWeight.identityHom.nonneg_memLp_indicator (p := p) (measurableSet_support hγ.1)
  simp [*]
  erw [fiber_projective_lines_eq_field B' N s hγ, fiberField,
    field_eq_two_lines_of_support B' ha hst, hF _ hk s, hF _ hi t]
  congr 1
  all_goals
    first
    | refine ProjectiveDigit.F_congr_on_measure_support B'
        (ha.base.add (ha.scaledMidpointDistance _)) (by assumption) (projective_vector_ne_zero _) ?_
    | intro v hv _
    intro x hx
    by_cases hz : γ x = 0
    · simp [hom, hz, baseTower, scaledMidpointDistance, residual_zero_weight]
    rcases (h x hx).resolve_left hz with ⟨a, b⟩
    have u := zero_lt_one.trans_le hx.1
    simp [hom]
    set w := γ x / x.toNNReal
    have hw : x * ↑w = γ x := by simp (disch := positivity) [w, mul_div_cancel₀]
    obtain ⟨hd, hf⟩ := uniform_limit_lower_and_map N w
      (by apply le_of_mul_le_mul_left _ u; rwa [mul_left_comm, hw, mul_comm])
      (by rw [← coe_le_coe]; norm_num; nlinarith)
    rcases direction_coeff_eq_residual_or_zero N s s fun h ↦ congrFun (hf h) s with ⟨hs, ht⟩
    rw [← coe_inj]
    simp [hst.symm, *, coe_base_coefficient, coe_sub_def, max_eq_left u.le]
  grind

end DigitFiltrationModel

/-- There is an integrable pointwise kernel computing the squared norm of every weighted projective fiber, independently of its coordinate and model. -/
theorem exists_fiber_norm_density (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsDigitWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsDigitWeight p γ → ∀ s, radialNorm (realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ ↦ fieldNormDensity (hom (baseTower N) (fun _ ↦ τ) μ)
    (fun t ↦ hom (scaledMidpointDistance N .infty t) (fun _ ↦ τ) μ), ?_,
    fun _ hg _ _ ↦ integrable_field_norm_density (admissible_fiber_field N _ hg), ?_⟩
  · simp [fieldNormDensity, hom, baseTower, scaledMidpointDistance, residual_zero_weight]
  · intro M B d d' hd γ g s
    rcases exists_measure_of_antitone_slices B hd with ⟨B', hm, -, hF⟩
    simp [*]
    erw [fiber_projective_lines_eq_field B' N s g,
      norm_sq_field_eq_integral B' (admissible_fiber_field N s g), hm]
    classical
    simp [fieldNormDensity, hom, scaledMidpointDistance, apply_ite toReal, Finset.sum_add_distrib]

/-- Two admissible weights with the prescribed sum and bump relations realize the localized three-point fiber as a convolution of two lines. -/
theorem exists_three_point_window_weights {η l : ℝ} (h : FlatLocus p η l) : ∃ mainLineWeight otherLineWeight : ℝ → ℝ≥0, IsDigitWeight p mainLineWeight
    ∧ IsDigitWeight p otherLineWeight ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, otherLineWeight μ ≤ thetaSeries η l ∧ mainLineWeight μ - thetaSeries η l = windowBump η l μ ∧
        (mainLineWeight μ + otherLineWeight μ : ℝ) = 3 * l) ∧
    ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        realPlaceFourierKernel p (projectiveTestNodes p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projectiveLineVector p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator mainLineWeight) (projectiveLineVector p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator otherLineWeight)
              (projectiveLineVector p d d' (2 : ZMod p)) := by
  have hl := h.scale_at_least_one
  rcases h with ⟨hp, hu, ht, hj, hk⟩
  let N := projectiveTestNodes p
  have hb := zero_lipschitz_base_coefficient N
  have hg := zero_lipschitz_direction_coefficient N (.some 6)
  have hc := @IsDigitWeight.const p _ l.toNNReal
  have hw u := (hb.isDigitWeight_hom hc).add ((hg u).isDigitWeight_hom hc)
  refine ⟨_, _, hw (.some 6), hw (.some 2), ?_, ?_⟩
  · rintro x ⟨a, b⟩
    have hm := zero_lt_one.trans_le a
    have he : η * l ≤ l := by nlinarith
    simp only [N, Pi.add_apply, ← coe_le_coe, ← coe_inj, coe_sub_def,
      NNReal.coe_add, coe_hom_of_nonneg hm.le, coe_base_coefficient, three_point_card hp,
      Nat.cast_ofNat, thetaSeries, windowBump, coe_toNNReal', windowUpperEndpoint, lo]
    rw [max_eq_left (by linarith)]
    set w := l.toNNReal / x.toNNReal
    have hw : x * ↑w = l := by
      simp (disch := positivity) [w, mul_div_cancel₀]
    have hs' := congrArg (fun z ↦ x * toReal z) (three_point_split_directions hp w).1
    rw [NNReal.coe_add, mul_add] at hs'
    refine and_assoc.mp ⟨?_, by linarith⟩
    have hn u := mul_nonneg hm.le (scaledMidpointDistance N (.some 6) u w).coe_nonneg
    have h6 := hn (.some 6)
    have h2 := hn (.some 2)
    by_cases m : 2 < 3 * w.toReal ∧ 3 * w.toReal < 4
    · rcases middle_regime_residual hp m.1 m.2 (.some 6) with ⟨hr, hd⟩
      erw [(direction_coeff_eq_residual_or_zero _ _ _ fun _ ↦ hd).1] at h6 hs' ⊢
      apply_fun (x * ·) at hr
      rw [mul_min_of_nonneg _ _ hm.le] at hr
      grind
    · let S (v : NNReal) := (uniformLimitScore N v).toReal ≤ v * (1 - η)
      suffices S w by
        have hr := mul_le_mul_of_nonneg_left this hm.le
        rw [← mul_assoc, hw] at hr
        have := mt (And.imp (lt_of_mul_lt_mul_left · hm.le) (lt_of_mul_lt_mul_left · hm.le)) m
        grind
      have H : (7 : ℝ) ≤ p := by exact_mod_cast hp
      -- Multiplication by p preserves the bound in both directions.
      have scale (v : NNReal) : S (p * v) ↔ S v := by
        unfold S uniformLimitScore
        rw [(limit_score_and_map_prime_mul _ (fun _ ↦ v)).1]
        push_cast
        rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity)]
      have bound (v : NNReal) (i : 2 < p * v.toReal) (j : 2 * v.toReal ≤ p)
          (z : v = w ∨ v * (1 + η / 2) ≤ 1 ∨ 1 ≤ v * (1 - η / 4)) : S v := by
        unfold S N
        by_cases n : 2 < 3 * v.toReal ∧ 3 * v.toReal < 4
        · rw [(middle_regime_residual hp n.1 n.2 .infty).1]
          clear * - z n m
          grind
        nlinarith only [ht, five_residual_le_of_outside_middle hp i j n, v.coe_nonneg]
      have ⟨u, r⟩ : ↑w ≤ l ∧ l ≤ p * w.toReal := by
        constructor <;> nlinarith only [a, b, hw, w.coe_nonneg]
      by_cases i : 2 < p * w.toReal
      · by_cases j : 2 * w.toReal ≤ p
        · exact bound w i j (.inl rfl)
        unfold windowUpperEndpoint at hk
        rw [← mul_div_cancel₀ w (by positivity : (p : NNReal) ≠ 0), scale]
        apply bound <;> push_cast
        rotate_left 2
        right; left
        all_goals field_simp; nlinarith only [H, hl, hu, hk, u, j]
      rw [← scale]
      apply bound <;> push_cast
      rotate_left 2
      right; right
      all_goals unfold lo at hj; nlinarith only [r, ht, hj, hl, H, i]
  · intro M B d d' hd S hS
    rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
    have hi := hc.nonneg_memLp_indicator hS
    simp [*, hF _ ((hw _).nonneg_memLp_indicator hS)]
    rw [fiber_projective_lines_eq_field B' _ _ hi, fiberField, field_eq_two_lines_of_support B'
      (admissible_fiber_field _ _ hi) (six_ne_two_projective hp) fun u ha hb μ _ ↦ by
        simp [hom, (three_point_split_directions hp _).2 u ha hb]]
    unfold N at *
    simp [hb.hom_indicator_eq_indicator_hom, (hg _).hom_indicator_eq_indicator_hom, indicator_add']

end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations

open Filter Topology MeasureTheory MetricCone CompleteCAT0Space HasSpliceSupportBounds Finset
open scoped BigOperators

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

theorem ker_le_of_factors_through {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := h

theorem ker_joint_eq_inf (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :
    Setoid.ker (commonRefinement Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff

theorem entropy_kernel_eq_of_support {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I) :
    partitionEntropy I (Setoid.ker Z) = H Z := (entropy_eq_kernel_partition_entropy (depends_on_iff_kernel_support.mpr h)).symm

theorem smul_realization_eq_realization_move (g : DigitRenamingGroup) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : g • W.F x = W.F (x.move g.1) :=
  FilteredSubspaceSystem.act_on_realized_test_function _ g h

theorem kernel_partition_admissible_of_local {Z : DigitSampleSpace → Γ} (h : Loc Z) : (IndexedPartitionFiltration.F (Setoid.ker Z)).HasFiniteFiltrationSupport :=
  h.imp fun _ hI => IndexedPartitionFiltration.isSupported_stepFiltration (depends_on_iff_kernel_support.mp hI)

theorem smul_partitionFiltration (g : DigitRenamingGroup) {Z : DigitSampleSpace → Γ} (h : Loc Z) : g • kernelPartitionFiltration W Z = kernelPartitionFiltration W (renameDigits g Z) := by
  simp only [kernelPartitionFiltration, smul_realization_eq_realization_move g (kernel_partition_admissible_of_local h),
    IndexedPartitionFiltration.stepFiltration_move_eq, ker_rename_digits]

theorem partitionFiltration_eq_of_mutual_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) :
    kernelPartitionFiltration W Z = kernelPartitionFiltration W Z' := by
  simp only [kernelPartitionFiltration, le_antisymm (ker_le_of_factors_through h') (ker_le_of_factors_through h)]

theorem partitionFiltration_fixed_by_stabilizer {Z : DigitSampleSpace → Γ} (h : Loc Z) : IsFixedOverVariable Z (kernelPartitionFiltration W Z) := fun g hg => by rw [smul_partitionFiltration g h, hg]

theorem partitionFiltration_equivariant [Fintype Γ] : Eqv (kernelPartitionFiltration W : (DigitSampleSpace → Γ) → W.M.F) := fun g _ hE => smul_partitionFiltration g hE.1

theorem partitionFiltration_const (c : Γ) : kernelPartitionFiltration W (fun _ => c) = 0 := by
  rw [kernelPartitionFiltration, show Setoid.ker (fun _ : DigitSampleSpace => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.realization_zero_test_function

/-- When a second variable factors through a local variable, their partition filtrations pair to the entropy of the second variable. -/
theorem pairing_partition_of_factors_through {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h
  have hs := depends_on_iff_kernel_support.mp hI
  have hk := ker_le_of_factors_through h'
  obtain ⟨hc, hi⟩ := IndexedPartitionFiltration.chainCompatible_and_innerProd_step hs hk
  simp only [kernelPartitionFiltration, W.realization_inner_eq_support_pairing hc, hi, entropy_kernel_eq_of_support (hs.trans hk)]

theorem norm_sq_partitionFiltration {Z : DigitSampleSpace → Γ} (h : Loc Z) : radialNorm (kernelPartitionFiltration W Z) ^ 2 = H Z :=
  (MetricCone.cone_pairing_self _).symm.trans (pairing_partition_of_factors_through h fun _ _ e => e)

private theorem pair_input_supp {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I ∧ ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z') I ∧
      ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker (commonRefinement Z Z')) I :=
  (h.commonRefinement h').imp fun _ hs =>
    have hI := depends_on_iff_kernel_support.mp hs
    have hk := ker_joint_eq_inf Z Z'
    ⟨hI.trans (hk ▸ inf_le_left), hI.trans (hk ▸ inf_le_right), hI⟩

/-- The slope law of a local partition filtration is centered Gaussian with variance equal to its entropy. -/
theorem law_partitionFiltration_gaussian {Z : DigitSampleSpace → Γ} (h : Loc Z) :
    (kernelPartitionFiltration W Z).slopeMeasure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  obtain ⟨I, hI⟩ := kernel_partition_admissible_of_local h
  have hn := (W.realization_mean_zero_and_norm ⟨I, hI⟩).2
  change radialNorm (kernelPartitionFiltration W Z) = _ at hn
  rw [kernelPartitionFiltration, GaussianRealization.realization_law_eq_gaussian W.chain ⟨I, hI⟩ hI,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one, ← hn]
  congr 1
  apply NNReal.eq
  rw [← norm_sq_partitionFiltration (W := W) h, Real.coe_toNNReal _ (sq_nonneg _)]
  rfl

/-- The distance between two local partition filtrations is bounded by the sum of square roots of their two conditional entropies. -/
theorem dist_partition_le_joint_entropy {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ √(H (commonRefinement Z Z') - H Z') + √(H (commonRefinement Z Z') - H Z) := by
  obtain ⟨I, h1, h2, h3⟩ := pair_input_supp h h'
  have e := W.realization_dist_le_inf_stat h1 h2
  rwa [← ker_joint_eq_inf, entropy_kernel_eq_of_support h1, entropy_kernel_eq_of_support h2, entropy_kernel_eq_of_support h3] at e

/-- Independent variables have orthogonal partition filtrations whose convolution is the joint partition filtration. -/
theorem partition_joint_eq_box_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') :
    kernelPartitionFiltration W (commonRefinement Z Z') = kernelPartitionFiltration W Z ⊞₂ kernelPartitionFiltration W Z' ∧ conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = 0 := by
  have hp := h.1.commonRefinement h.2.1
  obtain ⟨I, h1, h2, h3⟩ := pair_input_supp h.1 h.2.1
  have hs := W.realization_dist_sq_eq_inf_stat h1 h2
  rw [← ker_joint_eq_inf, entropy_kernel_eq_of_support h1, entropy_kernel_eq_of_support h2, entropy_kernel_eq_of_support h3, h.H] at hs
  let x := kernelPartitionFiltration W Z
  let y := kernelPartitionFiltration W Z'
  have e : conePairing x y = 0 := by
    have hd : dist x y ^ 2 = _ := hs (.inr (.inr rfl))
    rw [dist_sq_eq_norm_sq_sub_pairing, norm_sq_partitionFiltration h.1, norm_sq_partitionFiltration h.2.1] at hd
    linarith
  have hb := radial_norm_sq_box x y
  rw [e, norm_sq_partitionFiltration h.1, norm_sq_partitionFiltration h.2.1, mul_zero, add_zero] at hb
  refine ⟨eq_box_of_norm_and_pairing_bounds ((sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 ?_) ?_, e⟩
  · rw [norm_sq_partitionFiltration hp, h.H, hb]
  · rw [hb, pairing_partition_of_factors_through hp (DigitProbabilityLemmas.determined_by_pair_left Z Z'),
      pairing_partition_of_factors_through hp (DigitProbabilityLemmas.determined_by_pair_right Z Z')]

theorem law_mean_invariant_under_action (g : DigitRenamingGroup) (y : W.M.F) : (g • y).slopeMeasure = y.slopeMeasure ∧ (g • y).slopeMoment = y.slopeMoment :=
  ⟨RankedSubspaceSystem.map_filtration_slope_measure _ (W.subspace_action_preserves_rank g Unit) y, W.filtration_action_preserves_mean g y⟩

theorem opposite_compatible_smul_action (g : DigitRenamingGroup) {n n' y : W.M.F} (h : ValuedFiltration.IsSplitAlongFiltration n n' y) :
    ValuedFiltration.IsSplitAlongFiltration (g • n) (g • n') (g • y) :=
  (isometric_hom_preserves_convolution _ (W.subspace_action_preserves_rank g Unit)).2 h

theorem opposite_smul_action (g : DigitRenamingGroup) {n n' : W.M.F} (h : ValuedFiltration.IsOppositeFiltration n n') : ValuedFiltration.IsOppositeFiltration (g • n) (g • n') :=
  RankedSubspaceSystem.opposite_map_filtration _ (W.subspace_action_preserves_rank g Unit) h

theorem agreeOn_sdiff_eq_sup (A I : Finset RichIndex) : coordPartition (A \ I) = coordPartition A ⊔ complCoordPartition I := by
  refine le_antisymm (fun ω v h => ?_)
    (sup_le (coordPartition_anti sdiff_subset) complCoordPartition_le_diff)
  simp only [coordPartition_iff, mem_sdiff] at h
  rw [Setoid.sup_eq_eqvGen]
  refine .trans _ (PartitionSupport.spliceConfig I v ω) _ (.rel _ _ (.inl ?_)) (.rel _ _ (.inr ?_))
  · exact coordPartition_iff.2 fun _ _ => by simp [PartitionSupport.spliceConfig]; grind
  · exact complCoordPartition_iff.2 fun n hn => ite_eq_right hn

theorem off_block_sdiff_setoid_eq_inf (A I : Finset RichIndex) : complCoordPartition (A \ I) = coordPartition I ⊓ complCoordPartition A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, coordPartition_iff, complCoordPartition_iff, mem_sdiff]; grind

theorem coordinate_setoid_union_eq_inf (I J : Finset RichIndex) : coordPartition (I ∪ J) = coordPartition I ⊓ coordPartition J :=
  DigitProbabilityLemmas.coordinate_setoid_union_eq_inf I J

theorem agreeOutside_union_eq_sup (I J : Finset RichIndex) : complCoordPartition (I ∪ J) = complCoordPartition I ⊔ complCoordPartition J := by
  refine le_antisymm (fun ω v h => ?_)
    (sup_le (complCoordPartition_mono subset_union_left) (complCoordPartition_mono subset_union_right))
  simp only [complCoordPartition_iff, mem_union, not_or] at h
  rw [Setoid.sup_eq_eqvGen]
  refine .trans _ _ _ (.rel _ _ (.inl (PartitionSupport.complCoord_spliceConfig ω v))) (.rel _ _ (.inr ?_))
  exact complCoordPartition_iff.2 fun n hn => by
    by_cases hi : n ∈ I
    · exact ite_eq_left hi
    · exact (ite_eq_right hi).trans (h n ⟨hi, hn⟩)

theorem step_smul_action (g : DigitRenamingGroup) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

/-- An action that transports both support relations sends the corresponding generating steps into the transported support family. -/
theorem map_generated_steps_of_move {g : DigitRenamingGroup} {J J' : Finset RichIndex} (h₁ : (coordPartition J).move g.1 = coordPartition J')
    (h₂ : (complCoordPartition J).move g.1 = complCoordPartition J') {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J) :
    (W.act.hom g).app Unit U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  have h := hx.move h₁ h₂
  exact ⟨_, a, ⟨_, h⟩, h, W.realization_step_equivariant g x a ⟨_, hx⟩⟩

theorem generating_steps_mono_support {I J : Finset RichIndex} (h : I ⊆ J) :
    supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I ⊆ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, isSupportedFiltration_mono hx h, e⟩

theorem action_fixes_steps_of_disjoint_support {g : DigitRenamingGroup} {I J : Finset RichIndex} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.realization_step_equivariant g x a hx, hxJ.move_eq_self_of_disjoint hg hd]

theorem IsGeneratedAwayFiltration.move {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h₁ : (coordPartition I').move g.1 = coordPartition I)
    (h₂ : (complCoordPartition I').move g.1 = complCoordPartition I) {y : W.M.F} (h : IsGeneratedAwayFiltration W I' y) :
    IsGeneratedAwayFiltration W I (g • y) := fun t => by
  rw [step_smul_action]
  refine RankedSubspaceSystem.hom_app_mem_generated_closure (W.subspace_action_preserves_rank g Unit) (fun U hU => ?_) (h t)
  obtain ⟨J, hd, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  have ⟨ha, hb⟩ := (hA.mono (subset_union_right (s₁ := J ∪ I'))).renaming_fixes_coord_and_compl
  have hJ : J ⊆ (J ∪ I' ∪ A) \ I' := subset_sdiff.2
    ⟨subset_union_left.trans subset_union_left, hd.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, disjoint_sdiff, map_generated_steps_of_move ?_ ?_ (generating_steps_mono_support hJ hU)⟩
  · rw [agreeOn_sdiff_eq_sup, ConstraintTerm.partition_move_sup, ha, h₂, ← agreeOn_sdiff_eq_sup]
  · rw [off_block_sdiff_setoid_eq_inf, ConstraintTerm.partition_move_inf, h₁, hb, ← off_block_sdiff_setoid_eq_inf]

theorem is_closed_lattice_generated_unit (𝒰 : Set (W.M.Sub Unit)) : IsClosedValuedSublattice (W.M.generatedSubspaceClosure 𝒰 Unit) where
  top := by
    rw [← SubspaceSystem.Sub.subspace_pullback_zero (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.comap 0 (SubspaceSystem.IsGeneratedSubspace.bot Unit))
  bot := RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.bot Unit)
  sup := (RankedSubspaceSystem.isClosedFamily_generatedClosure 𝒰).sup
  inf := (RankedSubspaceSystem.isClosedFamily_generatedClosure 𝒰).inf
  lim := fun _ => RankedSubspaceSystem.mem_generated_closure_of_approx

/-- The filtrations generated away from a finite support form a closed cone. -/
theorem is_closed_cone_generated_away (I : Finset RichIndex) :
    IsBoxCone {y | IsGeneratedAwayFiltration W I y} ∧ IsClosed {y | IsGeneratedAwayFiltration W I y} :=
  have h := is_closed_lattice_generated_unit (W := W) (generatorsAwayFrom W I)
  ⟨⟨h.zero_filtration_step, fun c _ => h.smul_filtration_step c, fun _ hx _ => h.filtration_box_step hx⟩, h.isClosed_step_range_in_sublattice⟩

theorem IsGeneratedAwayFiltration.mono {I J : Finset RichIndex} {y : W.M.F} (h : IsGeneratedAwayFiltration W I y)
    (shift_scale_tendsto_atTop : J ⊆ I) : IsGeneratedAwayFiltration W J y :=
  fun t => RankedSubspaceSystem.generated_subspace_closure_mono
    (fun _ hU => by
      rcases hU with ⟨I', hd, hU⟩
      exact ⟨I', hd.mono_left shift_scale_tendsto_atTop, hU⟩) (h t)

theorem IsGeneratedAwayFiltration.g {I I' : Finset RichIndex} {y : W.M.F} (h : IsGeneratedAwayFiltration W I y) {g : DigitRenamingGroup}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : IsGeneratedAwayFiltration W I (g • y) := by
  refine h.move ?_ (PartitionSupport.complCoord_move_disjoint hg hd.symm)
  rw [← union_sdiff_cancel_right hd, agreeOn_sdiff_eq_sup, ConstraintTerm.partition_move_sup,
    (hg.mono subset_union_right).renaming_fixes_coord_and_compl.1, hg.renaming_fixes_coord_and_compl.2]

/-- A filtration is supported on a finite coordinate set if each step lies in the closure of the system generated from that set. -/
theorem supported_filtration_of_steps {I : Finset RichIndex} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.generatedSubspaceClosure (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) Unit) : IsFixedOffCoordinates I y :=
  fun g _ hg hd => ValuedFiltration.ext (funext fun t => by
    rw [step_smul_action]
    exact RankedSubspaceSystem.hom_app_eq_self_on_generated_closure (W.subspace_action_preserves_rank g Unit)
        (fun _ => action_fixes_steps_of_disjoint_support hg hd.symm) (h t))

theorem realization_supported_of_input_support {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) : IsFixedOffCoordinates I (W.F x) :=
  supported_filtration_of_steps fun t => RankedSubspaceSystem.generated_mem_generated_closure (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

/-- Every subspace generated by filtration steps is already generated by steps from some finite coordinate set. -/
theorem exists_finite_support_of_generated {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps ι S) :
    ∃ I, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, hJ⟩ := And.intro hA hB
    refine ⟨I ∪ J, ?_⟩ <;> constructor
    all_goals
      first
      | exact hI.mono fun _ hU => .gen (generating_steps_mono_support subset_union_left hU)
      | exact hJ.mono fun _ hU => .gen (generating_steps_mono_support subset_union_right hU)
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

/-- Every filtration in a dense system admits an approximation with finitely many distinct steps generated from a single finite support. -/
theorem exists_finite_step_support_approx (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset RichIndex) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, supportSubspaceClass⟩ := Metric.dense_iff.1
    (ValuedFiltration.dense_finite_range_steps_in_dense_set (𝒟 := {S | SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps Unit S}) (.gen W.top_mem_generating_filtration_steps) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a => by
        change a ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps Unit
        rw [FilteredSubspaceSystem.IsDense.dense]
        trivial) y ε hε
  have := fin.fintype
  choose I hI using fun S : Set.range z.step => exists_finite_support_of_generated (S.2.choose_spec ▸ supportSubspaceClass _)
  refine ⟨univ.sup I, z, (Metric.mem_ball'.1 hz).le, fin, fun t => ?_⟩
  let S : Set.range z.step := ⟨_, t, rfl⟩
  exact (hI S).mono fun _ hU =>
    .gen (generating_steps_mono_support (le_sup (mem_univ S)) hU)

/-- An involutive coordinate permutation transports the agreement and complement agreement relations back from the image support. -/
private theorem move_support_relations_involutive {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (permuteDigitIndex τ))
    (A : Finset RichIndex) : ConstraintTerm.move (digitCoordinatePermutation τ) (coordPartition (A.image (permuteDigitIndex τ))) = coordPartition A ∧
      ConstraintTerm.move (digitCoordinatePermutation τ) (complCoordPartition (A.image (permuteDigitIndex τ))) = complCoordPartition A := by
  let σ : Equiv.Perm RichIndex := ⟨permuteDigitIndex τ, permuteDigitIndex τ, inv, inv⟩
  have e : RenamingPerm.coordPermAction σ (fun _ => rfl) = digitCoordinatePermutation τ :=
    Equiv.symm_bijective.injective (Equiv.ext fun _ => rfl)
  have hA : (A.image (permuteDigitIndex τ)).image σ = A := by
    rw [image_image, show σ ∘ permuteDigitIndex τ = id from funext inv, image_id]
  rw [← e]
  exact ⟨(RenamingPerm.coordPartition_move_coordPerm (σ := σ) (fun _ => rfl) _).trans (congrArg coordPartition hA),
    (RenamingPerm.complCoord_move_coordPerm (σ := σ) (fun _ => rfl) _).trans (congrArg complCoordPartition hA)⟩

theorem IsFixedOffCoordinates.complCoordPartition {I I' : Finset RichIndex} {y : W.M.F} (h : IsFixedOffCoordinates I y) (hd : Disjoint I' I) :
    IsGeneratedAwayFiltration W I' y := by
  refine (is_closed_cone_generated_away I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, hs⟩ := exists_finite_step_support_approx y (half_pos hε)
  obtain ⟨g, I'', hdisj, ex⟩ := exists_fresh_digit_block_swap I' (I ∪ J)
  simp only [disjoint_union_right] at hdisj
  have fix := h g _ (IsDigitBlockSwap.renaming ex).1 (disjoint_union_right.2 ⟨hd.symm, hdisj.2.1.symm⟩)
  obtain ⟨τ, hg, inv, hi, -⟩ := ex
  obtain ⟨h1, h2⟩ := move_support_relations_involutive inv I'
  rw [← hg, hi] at h1 h2
  refine ⟨g • z, IsGeneratedAwayFiltration.move h1 h2 fun t => RankedSubspaceSystem.generated_mem_generated_closure
    ((hs t).mono (𝒱 := generatorsAwayFrom W I'') fun _ hU => .gen ⟨J, hdisj.2.2, hU⟩), ?_⟩
  rw [← fix, _root_.dist_smul]
  linarith

end Shukta.DigitFiltrations
end
end
end
