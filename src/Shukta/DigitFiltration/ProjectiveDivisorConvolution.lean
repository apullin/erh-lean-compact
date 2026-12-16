module

public import Shukta.DigitFiltration.ProjectivePolynomialSections
public import Mathlib
public import Shukta.PolynomialFiltration.ProjectiveFamilyCompletion
public import Shukta.PolynomialFiltration.ProjectiveJetPairings

/-! Constructs indexed projective convolution from normalized divisor evaluations, proves its degree, slope law, shift, and Frobenius identities, and reconstructs rational families through finite divisor approximation. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open ValuedFiltration (unitStep IsSplitAlongFiltration smul_filtration_step IsOppositeFiltration step_unit_step IsSplitElement step_discretize_levels step_truncate_range bounded_support_truncate_range unit_step_bot_eq_zero step_translate_levels)
variable {K : Type} [Field K]
open Finset
open PolynomialFiltrations MetricCone Topology Filter MeasureTheory Polynomial CompleteCAT0Space RankedSubspaceSystem SubspaceSystem

namespace IndexedConvolution

section

variable [Infinite K] {M : RankedSubspaceSystem.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => IsAdmissibleReindexing.frobeniusAction K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → DigitFiltration M) (s : OnePoint K)

private theorem indexed_conv_eq_of_tendsto {x : DigitFiltration M} (h : Tendsto (indexedConvApprox Λ nd y s) atTop (𝓝 x)) : indexedConv p nd y s = x :=
  tendsto_nhds_unique (tendsto_indexed_conv_approx p nd y s) h

/-- Shifts by normalized integers pass through the indexed convolution as their sum for scaled integral inputs. -/
theorem indexed_conv_shift_scaled_int {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (q : Fin k → ℤ) :
    indexedConv p nd (fun v => (w v).translateLevels (q v / (Λ).Q f)) s = (indexedConv p nd w s).translateLevels (∑ v, q v / (Λ).Q f) := by
  have hQ := level_scale_ne_zero Λ f
  have sh : ∀ v, (Λ).Q f • (w v).translateLevels (q v / (Λ).Q f) = ((Λ).Q f • w v).translateLevels (q v) := fun v => by
    rw [ValuedFiltration.smul_shift_filtration hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, IsBoundedIntegralFiltration ((Λ).Q f • (w v).translateLevels (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact ((h v).translateLevels _).mono (Nat.add_le_add_left (single_le_sum (fun i _ => (q i).natAbs.zero_le) (mem_univ v)) R)
  have key := indexed_round_conv_shift (nd.trans (downEmbedding Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).translateLevels (q v / (Λ).Q f)) R _ ((Λ).inverseIterate f s) q fun v => by
      rw [(h v).truncateToIntegralFiltration, (hl v).truncateToIntegralFiltration, sh]
  rw [indexed_conv_eq_scaled_of_integral nd s h, indexed_conv_eq_scaled_of_integral nd s (w := fun v => (w v).translateLevels _) hl, scaledConv, scaledConv, key,
    ValuedFiltration.smul_shift_filtration (inv_ne_zero hQ)]
  simp [mul_sum, div_eq_inv_mul]

private theorem tendsto_floor_mul_div (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)) tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    bound

/-- Shifting each indexed input by a real constant shifts the convolution by the sum of those constants. -/
theorem indexed_conv_shift (c : Fin k → ℝ) :
    indexedConv p nd (fun v => (y v).translateLevels (c v)) s = (indexedConv p nd y s).translateLevels (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (tendsto_floor_mul_div (c v)).comp (tendsto_frobenius_scale_atTop p)
  refine tendsto_nhds_unique (tendsto_indexed_conv p nd s fun v => ValuedFiltration.tendsto_filtration_shift (tendsto_scaled_round p (y v)) (hc v)) ?_
  refine (ValuedFiltration.tendsto_filtration_shift (tendsto_indexed_conv p nd s fun v => tendsto_scaled_round p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (indexed_conv_shift_scaled_int p nd s (scaled_round_is_integral _ f y) _).symm

/-- The indexed convolution of two inputs is their binary box sum. -/
theorem indexed_conv_fin_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → DigitFiltration M) : indexedConv p nd y s = y 0 ⊞₂ y 1 :=
  indexed_conv_eq_of_tendsto p nd y s <| ((continuous_cone_box.tendsto _).comp
    ((tendsto_scaled_round p (y 0)).prodMk_nhds (tendsto_scaled_round p (y 1)))).congr fun f => by
      simp [indexedConvApprox, scaledConv, indexed_round_conv_fin_two, smul_box_distrib, indexedStep]

theorem indexed_conv_fin_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → DigitFiltration M) : indexedConv p nd y s = 0 :=
  indexed_conv_eq_of_tendsto p nd y s <| tendsto_const_nhds.congr fun f => by rw [indexedConvApprox, scaledConv, indexed_round_conv_fin_zero, smul_cone_origin]

/-- For integral data the indexed convolution intertwines inverse Frobenius transport and simultaneous prime power scaling. -/
theorem indexed_conv_frobenius_of_integral {f R : ℕ} {w : Fin k → DigitFiltration M} (h : IsScaledIntegral Λ f w R) (e : ℕ) :
    indexedConv p (nd.trans (downEmbedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).inverseIterate e s) = (Λ).Q e • indexedConv p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, level_scale_add, mul_comm]
  have hnd : (nd.trans (downEmbedding Λ e)).trans (downEmbedding Λ f) = nd.trans (downEmbedding Λ (f + e)) :=
    Function.Embedding.ext fun v => (down_add_levels _ f e _).symm
  rw [indexed_conv_eq_scaled_of_integral _ _ (R := p ^ e * R) fun v => hQ v ▸ h.lift e v, indexed_conv_eq_scaled_of_integral nd s h,
    ← scaled_conv_lift_level nd s h e]
  simp only [scaledConv, hQ, hnd, ← down_add_levels, smul_smul, level_scale_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (level_scale_ne_zero _ e), one_mul]

/-- The indexed convolution intertwines inverse Frobenius transport with simultaneous scaling of all inputs. -/
theorem indexed_conv_frobenius (e : ℕ) :
    indexedConv p (nd.trans (downEmbedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).inverseIterate e s) = (Λ).Q e • indexedConv p nd y s := by
  have hs : ∀ {x : ℕ → DigitFiltration M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (continuous_cone_smul.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (tendsto_indexed_conv p _ _ fun v => hs (tendsto_scaled_round p (y v))) ?_
  exact (hs (tendsto_indexed_conv p nd s fun v => tendsto_scaled_round p (y v))).congr fun f =>
    (indexed_conv_frobenius_of_integral p nd s (scaled_round_is_integral _ f y) e).symm


end

section

variable {M : RankedSubspaceSystem.{0} K} {k : ℕ}

/-- The finite set of projective nodes is exactly the range of the given embedding. -/
def EnumeratesNodes (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

/-- The canonical embedding enumerating a finite set of projective points by its cardinality. -/
def nodeEnumeration (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

theorem node_enumeration_spec (N : Finset (OnePoint K)) : EnumeratesNodes (nodeEnumeration N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [nodeEnumeration]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

theorem node_at_mem (N : Finset (OnePoint K)) (v : Fin N.card) : nodeEnumeration N v ∈ N := (N.equivFin.symm v).2

theorem sum_node_at_eq_finset_sum {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (nodeEnumeration N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (sum_coe_sort N F)

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
/-- Transport of an indexed family or its enumeration along an embedding. -/
theorem EnumeratesNodes.imageUnderEmbedding [DecidableEq (OnePoint K)] (h : EnumeratesNodes nd N) (r : OnePoint K ↪ OnePoint K) :
    EnumeratesNodes (nd.trans r) (N.image r) := by simp_all [EnumeratesNodes]

theorem EnumeratesNodes.exists_finite_presentation_of_nonzero {k' : ℕ} {targetNodes : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : EnumeratesNodes nd N)
    (h' : EnumeratesNodes targetNodes N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, targetNodes (e v) = nd v) ∧
      ∀ w ∉ Set.range e, targetNodes w ∉ N := by
  choose f hf using fun v => (h' (nd v)).1 (sub ((h _).2 ⟨v, rfl⟩))
  refine ⟨⟨f, fun a b hab => nd.injective (by grind)⟩, hf, fun w hw hN => ?_⟩
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, targetNodes.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : EnumeratesNodes nd N) (z : OnePoint K → DigitFiltration M) (s : OnePoint K)
include h

/-- An enumeration of the nodes identifies the rounded convolution with the corresponding indexed divisor fiber. -/
theorem EnumeratesNodes.rounded_conv_eq_of_enumeration (R : ℕ) : roundedConv N z R s = indexedRoundConv nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.exists_finite_presentation_of_nonzero (node_enumeration_spec N) subset_rfl
  refine (divisor_fiber_eq_indexed_round_conv (nodeEnumeration N) (fun v => z (nodeEnumeration N v)) R s (nodeDivisorData N z R)
    (fun v => indexed_divisor_factor_at_node (nodeEnumeration N) (fun v => z (nodeEnumeration N v)) R v) fun _ => rfl).trans ?_
  exact indexed_round_conv_zero_extension nd _ R s e he (fun v => by simp_all) fun w hw => absurd (node_at_mem N w) (hout w hw)

theorem EnumeratesNodes.conv_approx_eq_indexed_approx (Λ : IsAdmissibleReindexing K) : convApprox Λ N z s = indexedConvApprox Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.imageUnderEmbedding (downEmbedding Λ f)).rounded_conv_eq_of_enumeration (fun v => Λ.Q f • z (Λ.up f v)) (Λ.inverseIterate f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => indexedRoundConv (nd.trans (downEmbedding Λ f)) y (f * Λ.q ^ f) (Λ.inverseIterate f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.inverseIterate f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.up_apply_inverse_iterate]

theorem EnumeratesNodes.conv_smul_box_eq (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    projectiveConv p N z s = indexedConv p nd (fun v => z (nd v)) s := by
  rw [projectiveConv, indexedConv, h.conv_approx_eq_indexed_approx]

end

end IndexedConvolution

section

open IndexedConvolution
variable [Infinite K] {M : RankedSubspaceSystem.{0} K}
theorem rounded_conv_eq_of_enumeration {k : ℕ} (D : DivisorFiltrationData M k) (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : roundedConv N z R s = D.divisorFiltration.evaluationFiber (toRealCoordinates s) :=
  (EnumeratesNodes.rounded_conv_eq_of_enumeration (nd := ⟨nd, node_injective_of_factor_zero D hg⟩) hN z s R).trans
    (divisor_fiber_eq_indexed_round_conv _ (fun v => z (nd v)) R s D hg fun v => by rw [← hz v, ((D.int v).mono (hR v)).truncateToIntegralFiltration]).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) (s : OnePoint K)
local notation "Λ" => IsAdmissibleReindexing.frobeniusAction K p
private theorem conv_eq_indexed_canonical : projectiveConv p N z s = indexedConv p (nodeEnumeration N) (fun v => z (nodeEnumeration N v)) s := (node_enumeration_spec N).conv_smul_box_eq z s p
omit [Infinite K] in
theorem down_prime_point_embedding [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    inverseIterate p e (primePointEmbedding (K := K) p v) = primePointEmbedding p v ∧ (IsAdmissibleReindexing.frobeniusAction K p).up e (primePointEmbedding (K := K) p v) = primePointEmbedding p v := by
  have up : (Λ).up e (primePointEmbedding (K := K) p v) = primePointEmbedding p v := by
    cases v
    · rfl
    exact congrArg some <| Function.iterate_fixed (f := ⇑(frobeniusEquiv K p)) (by rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ZMod.pow_card]) e
  exact ⟨(congrArg (inverseIterate p e) up).symm.trans (IsAdmissibleReindexing.inverse_iterate_apply_up ..), up⟩
/-- The normalized Frobenius divisor approximations converge to the projective convolution. -/
theorem tendsto_conv_approx : Tendsto (convApprox (IsAdmissibleReindexing.frobeniusAction K p) N z s) atTop (𝓝 (projectiveConv p N z s)) := by
  rw [(node_enumeration_spec N).conv_approx_eq_indexed_approx, conv_eq_indexed_canonical]
  exact tendsto_indexed_conv_approx p ..
/-- Uniformly integral inputs have projective convolution equal to their rounded divisor evaluation. -/
theorem projective_conv_eq_rounded {R : ℕ} (hz : ∀ v ∈ N, IsBoundedIntegralFiltration (z v) R) : projectiveConv p N z s = roundedConv N z R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [IsAdmissibleReindexing.Q]
  have hr : ∀ t, (Λ).inverseIterate 0 t = t := by simp
  rw [conv_eq_indexed_canonical, (node_enumeration_spec N).rounded_conv_eq_of_enumeration,
    indexed_conv_eq_scaled_of_integral (nodeEnumeration N) s (f := 0) fun v => by rw [hQ, one_smul]; exact hz _ (node_at_mem N v)]
  simp only [scaledConv, hQ, hr, inv_one, one_smul, show (nodeEnumeration N).trans (downEmbedding Λ 0) = nodeEnumeration N from Function.Embedding.ext fun v => hr _]
/-- Divisor data representing the prescribed nodes and filtrations evaluate to their projective convolution. -/
theorem projective_conv_eq_divisor_fiber {k : ℕ} (D : DivisorFiltrationData M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : projectiveConv p N z s = D.divisorFiltration.evaluationFiber (toRealCoordinates s) := by
  have hR : ∀ v, D.R v ≤ D.totalWindowRadius := fun v => single_le_sum (by simp) (by simp)
  refine (projective_conv_eq_rounded p N z s fun v hv => ?_).trans (rounded_conv_eq_of_enumeration D N z _ nd hN hg hz hR s)
  obtain ⟨i, rfl⟩ := (hN v).1 hv
  exact hz i ▸ (D.int i).mono (hR i)
theorem projective_conv_congr_nodes (h : ∀ v ∈ N, z v = z' v) : projectiveConv p N z s = projectiveConv p N z' s := by
  simp [conv_eq_indexed_canonical, h _ (node_at_mem N _)]
/-- Enlarging the node set by points with zero filtration leaves the convolution unchanged. -/
theorem projective_conv_eq_of_zero_extension {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    projectiveConv p N' z s = projectiveConv p N z s := by
  obtain ⟨e, hn, out⟩ := (node_enumeration_spec N).exists_finite_presentation_of_nonzero (node_enumeration_spec N') h
  simp only [conv_eq_indexed_canonical]
  refine indexed_conv_eq_of_tendsto p _ _ s ((tendsto_indexed_conv_approx p _ _ s).congr fun f => ?_)
  simp [indexedConvApprox, scaledConv]
  rw [indexed_round_conv_zero_extension ((nodeEnumeration N).trans (downEmbedding Λ f)) (fun v => (Λ).Q f • z (nodeEnumeration N v)) _ _ e
    (y' := fun v => (Λ).Q f • z (nodeEnumeration N' v)) (fun v => by simp_all) (fun v => by simp_all) fun w hw => by simp [h0 _ (node_at_mem N' w) (out w hw)]]
/-- The distance between two projective convolutions is bounded by the sum of the input distances over the nodes. -/
theorem dist_projective_conv_le : dist (projectiveConv p N z s) (projectiveConv p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [conv_eq_indexed_canonical, conv_eq_indexed_canonical, ← sum_node_at_eq_finset_sum]
  exact dist_indexed_conv_le p ..
private theorem dist_conv_le_card_mul {x y : OnePoint K → DigitFiltration M} {r : ℝ}
    (h : ∀ v ∈ N, dist (x v) (y v) ≤ r) :
    dist (projectiveConv p N x s) (projectiveConv p N y s) ≤ N.card * r :=
  (dist_projective_conv_le p N x y s).trans <| by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h

theorem projective_conv_zero : projectiveConv p N (fun _ => (0 : DigitFiltration M)) s = 0 := by
  rw [projective_conv_eq_of_zero_extension p _ s (empty_subset N) fun _ _ _ => rfl, conv_eq_indexed_canonical]
  exact indexed_conv_fin_zero p ..
/-- The norm of the projective convolution is bounded by the sum of the input norms. -/
theorem norm_projective_conv_le_sum : radialNorm (projectiveConv p N z s) ≤ ∑ v ∈ N, radialNorm (z v) := by
  simpa only [radialNorm, projective_conv_zero] using dist_projective_conv_le p N z (fun _ => 0) s
/-- The pairing of a projective convolution with a fixed filtration dominates the sum of its node pairings. -/
theorem sum_pairing_le_projective_conv (u : DigitFiltration M) : ∑ v ∈ N, conePairing (z v) u ≤ conePairing (projectiveConv p N z s) u := by
  rw [conv_eq_indexed_canonical, ← sum_node_at_eq_finset_sum]
  have hip : ∀ {x : ℕ → DigitFiltration M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => conePairing (x f) u) atTop (𝓝 (conePairing x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((continuous_cone_pairing (X := DigitFiltration M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (tendsto_scaled_round p _))
    (hip (tendsto_indexed_conv_approx p _ _ s)) fun f => ?_
  simp [indexedConvApprox, scaledConv, indexedStep, cone_pairing_smul_left, ← mul_sum]
  gcongr
  exact sum_pairing_le_indexed_round_conv _ _ _ _ u
/-- The degree of a projective convolution equals the sum of the node filtration degrees. -/
theorem degree_projective_conv : (projectiveConv p N z s).slopeMoment = ∑ v ∈ N, (z v).slopeMoment := by
  rw [conv_eq_indexed_canonical, ← sum_node_at_eq_finset_sum]
  refine tendsto_nhds_unique ((ValuedFiltration.continuous_filtration_mean.tendsto _).comp (tendsto_indexed_conv_approx p _ _ s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (ValuedFiltration.continuous_filtration_mean.tendsto _).comp (tendsto_scaled_round p _)).congr fun f => ?_
  simp [indexedConvApprox, scaledConv, indexedStep, ValuedFiltration.slope_moment_smul, degree_indexed_round_conv, mul_sum]
/-- The law of a projective convolution is independent of the evaluation point. -/
theorem norm_projective_conv_eq (s' : OnePoint K) : radialNorm (projectiveConv p N z s) = radialNorm (projectiveConv p N z s') := by
  have h : (projectiveConv p N z s).slopeMeasure = (projectiveConv p N z s').slopeMeasure := by
    rw [conv_eq_indexed_canonical, conv_eq_indexed_canonical]
    exact ValuedFiltration.law_eq_of_tendsto_step_rank_eq (tendsto_indexed_conv_approx p _ _ s) (tendsto_indexed_conv_approx p _ _ s') fun f a => by
      simp [indexedConvApprox, scaledConv]
      rw [smul_filtration_step (inv_ne_zero (level_scale_ne_zero _ f)), smul_filtration_step (inv_ne_zero (level_scale_ne_zero _ f)),
        indexed_round_conv_step_rank_eq]
  replace h := congrArg (fun μ : Measure ℝ => ∫ a, a ^ 2 ∂μ) h
  simp [← ValuedFiltration.radial_norm_sq_eq_slope_second_moment] at h
  simp_all [radialNorm]
/-- Stepwise inclusion at every node implies stepwise inclusion of the resulting convolution. -/
theorem projective_conv_step_mono (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (projectiveConv p N z s).step a ≤ (projectiveConv p N z' s).step a := by
  rw [conv_eq_indexed_canonical, conv_eq_indexed_canonical]
  refine ValuedFiltration.isClosed_valuation_order.mem_of_tendsto ((tendsto_indexed_conv_approx p _ _ s).prodMk_nhds (tendsto_indexed_conv_approx p _ _ s)) (.of_forall fun f => ?_) a
  exact ValuedFiltration.filtration_smul_mono _ (indexed_round_conv_mono _ _ _ _ _ fun v => ValuedFiltration.filtration_smul_mono _ (h _ (node_at_mem N v)))
/-- Arbitrary real shifts of the input filtrations shift the convolution by the sum over the node set. -/
theorem projective_conv_shift (c : OnePoint K → ℝ) :
    projectiveConv p N (fun v => (z v).translateLevels (c v)) s = (projectiveConv p N z s).translateLevels (∑ v ∈ N, c v) := by
  rw [conv_eq_indexed_canonical, conv_eq_indexed_canonical, ← sum_node_at_eq_finset_sum]
  exact indexed_conv_shift p _ _ s _
/-- The convolution on a pair of distinct projective nodes is the binary box sum. -/
theorem projective_conv_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : projectiveConv p {a, b} z s = z a ⊞₂ z b := by
  rw [(show EnumeratesNodes (⟨![a, b], fun i j _ => by fin_cases i <;> fin_cases j <;> simp_all⟩ : Fin 2 ↪ OnePoint K) {a, b} from fun v => by aesop).conv_smul_box_eq]
  exact indexed_conv_fin_two p ..
theorem projective_conv_singleton (a : OnePoint K) : projectiveConv p {a} z s = z a := by
  rw [(show EnumeratesNodes (⟨fun _ => a, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ OnePoint K) {a} from fun v => by aesop).conv_smul_box_eq]
  exact indexed_conv_eq_of_tendsto p _ _ s <| (tendsto_scaled_round p (z a)).congr fun f => by rw [indexedConvApprox, scaledConv, indexed_round_conv_fin_one]; rfl
/-- Transporting the nodes and evaluation point by inverse Frobenius while scaling the inputs scales the convolution by the same prime power. -/
theorem projective_conv_frobenius [DecidableEq (OnePoint K)] (e : ℕ) :
    projectiveConv p (N.image (inverseIterate p e)) (fun v => (p : ℝ≥0) ^ e • z ((Λ).up e v)) (inverseIterate p e s) =
      (p : ℝ≥0) ^ e • projectiveConv p N z s := by
  rw [(show EnumeratesNodes ((nodeEnumeration N).trans (downEmbedding Λ e)) (N.image (inverseIterate p e)) from (node_enumeration_spec N).imageUnderEmbedding _).conv_smul_box_eq, conv_eq_indexed_canonical]
  simpa only [Function.Embedding.trans_apply, downEmbedding, Function.Embedding.coeFn_mk, IsAdmissibleReindexing.up_apply_inverse_iterate, frobenius_scale_eq_prime_pow] using
    indexed_conv_frobenius p _ (fun i => z (nodeEnumeration N i)) s e
/-- For prime-field nodes, prime power scaling commutes with convolution after inverse Frobenius transport of the evaluation point. -/
theorem projective_conv_prime_nodes_smul [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    projectiveConv p (C.map (primePointEmbedding p)) (fun v => (p : ℝ≥0) ^ e • z v) (inverseIterate p e s) =
      (p : ℝ≥0) ^ e • projectiveConv p (C.map (primePointEmbedding p)) z s := by
  classical
  rw [← projective_conv_frobenius, show (C.map (primePointEmbedding p)).image (inverseIterate p e) = C.map (primePointEmbedding (K := K) p) by ext; simp [down_prime_point_embedding]]
  refine projective_conv_congr_nodes p _ _ _ _ fun v hv => ?_
  obtain ⟨u, -, rfl⟩ := mem_map.1 hv
  rw [(down_prime_point_embedding p e u).2]
/-- The projective convolution is invariant under simultaneous changes of coordinates on its nodes and evaluation point. -/
theorem projective_conv_gl_action [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    projectiveConv p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = projectiveConv p N z s := by
  have hr : EnumeratesNodes ((nodeEnumeration N).trans ⟨_, MulAction.injective γ⟩) (N.image (γ • ·)) := (node_enumeration_spec N).imageUnderEmbedding _
  have hr' : ∀ f t, (Λ).inverseIterate f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).inverseIterate f t := fun f t => by
    rw [show (Λ).inverseIterate f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) from rfl, OnePoint.map_smul]
  rw [hr.conv_smul_box_eq, conv_eq_indexed_canonical]
  simp 
  refine indexed_conv_eq_of_tendsto p _ _ (γ • s) ((tendsto_indexed_conv_approx p _ _ s).congr fun f => ?_)
  simp [indexedConvApprox, scaledConv]
  rw [hr', indexed_round_conv_gl_action ((nodeEnumeration N).trans (downEmbedding Λ f)) _ _ _ _
    (targetNodes := ((nodeEnumeration N).trans ⟨_, MulAction.injective γ⟩).trans (downEmbedding Λ f)) fun v => by
    aesop]
/-- A rank-preserving homomorphism commutes with projective convolution. -/
theorem projective_conv_map_hom {M' : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M') (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    projectiveConv p N (fun v => RankedSubspaceSystem.mapFiltration φ hφ (z v)) s = RankedSubspaceSystem.mapFiltration φ hφ (projectiveConv p N z s) := by
  rw [conv_eq_indexed_canonical, conv_eq_indexed_canonical]
  exact indexed_conv_eq_of_tendsto p _ _ s <| ((isometry_map_filtration φ hφ).continuous.tendsto _ |>.comp (tendsto_indexed_conv_approx p _ _ s)).congr
    fun f => by simp [indexedConvApprox, scaledConv, map_filtration_smul, ← indexed_round_conv_map_hom]

end

namespace ConvolutionApproximation

section

open IndexedConvolution
variable {M : RankedSubspaceSystem.{0} K}

section IntegralTriple
variable (p : ℕ) [Fact p.Prime]

theorem prime_pow_nnreal_ne_zero (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_prime_pow_atTop : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

variable [CharP K p] [PerfectRing K p]

abbrev scaledRound := IndexedConvolution.indexedStep (IsAdmissibleReindexing.frobeniusAction K p) (M := M)

theorem smul_scaled_round_eq_round (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • scaledRound p f z = truncateToIntegralFiltration (p ^ f * f) ((p : ℝ≥0) ^ f • z) := by
  rw [scaledRound, indexedStep, frobenius_scale_eq_prime_pow,
    smul_inv_smul₀ (prime_pow_nnreal_ne_zero p f), mul_comm f]
  rfl

theorem integral_smul_scaled_round (f : ℕ) (z : M.F) : IsBoundedIntegralFiltration ((p : ℝ≥0) ^ f • scaledRound p f z) (p ^ f * f) :=
  smul_scaled_round_eq_round p f z ▸ truncate_to_integral_is_bounded _ _

theorem scaled_round_step_mem {𝒟 : Set (DigitSubspace M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (scaledRound p f z).step a ∈ 𝒟 := by
  rw [scaledRound, indexedStep, frobenius_scale_eq_prime_pow, smul_filtration_step (inv_ne_zero (prime_pow_nnreal_ne_zero p f)), truncateToIntegralFiltration, step_discretize_levels, step_truncate_range]
  split_ifs <;> simp_all [smul_filtration_step (prime_pow_nnreal_ne_zero p f)]
end IntegralTriple


theorem node_first_rows_pairwise_independent {a b : OnePoint K} (h : a ≠ b) :
    projectiveChartMatrix a 0 0 * projectiveChartMatrix b 0 1 ≠ projectiveChartMatrix a 0 1 * projectiveChartMatrix b 0 0 := by
  cases a <;> cases b <;> simp_all [projectiveChartMatrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

/-- The divisor data realize the transported nodes, scaled input filtrations and scaled projective convolution fibers. -/
structure IsConvolutionModel (f : ℕ) (y : OnePoint K → DigitFiltration M) (D : DivisorFiltrationData M N.card) : Prop where
  g : D.g = fun v => projectiveChartMatrix (inverseIterate p f (nodeEnumeration N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (nodeEnumeration N v)
  fib : ∀ s, D.divisorFiltration.evaluationFiber (toRealCoordinates (inverseIterate p f s)) = (p : ℝ≥0) ^ f • projectiveConv p N y s

/-- Filtrations integral after prime power scaling have a divisor model with the corresponding scaled convolution fibers. -/
theorem exists_model_of_scaled_integral (f : ℕ) {y : OnePoint K → DigitFiltration M} (hy : ∀ v ∈ N, ∃ R, IsBoundedIntegralFiltration ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, IsConvolutionModel p N f y D := by
  classical
  choose! R hR using hy
  let D : DivisorFiltrationData M N.card :=
    { g := fun v => projectiveChartMatrix (inverseIterate p f (nodeEnumeration N v))
      det := fun v => by simp [projective_chart_det_eq_one]
      pairwise_distinct_directions := fun v w hvw => node_first_rows_pairwise_independent
        ((nodeEnumeration N |>.trans (downEmbedding (IsAdmissibleReindexing.frobeniusAction K p) f)).injective.ne hvw)
      z := fun v => (p : ℝ≥0) ^ f • y (nodeEnumeration N v)
      R := fun v => R (nodeEnumeration N v)
      int := fun v => hR _ (node_at_mem N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← projective_conv_frobenius]
  refine (projective_conv_eq_divisor_fiber p _ _ _ D (fun v => inverseIterate p f (nodeEnumeration N v)) ((node_enumeration_spec N).imageUnderEmbedding (downEmbedding (IsAdmissibleReindexing.frobeniusAction K p) f)) (fun v => (chart_row_eval_eq_zero_iff _ _).2 rfl) fun v => ?_).symm
  rw [IsAdmissibleReindexing.up_apply_inverse_iterate]

/-- The normalized rounded inputs at each level have a divisor model realizing their scaled convolution fibers. -/
theorem exists_model_scaled_round (f : ℕ) (z : OnePoint K → DigitFiltration M) : ∃ D, IsConvolutionModel p N f (fun v => scaledRound p f (z v)) D :=
  exists_model_of_scaled_integral p N f fun v _ => ⟨_, integral_smul_scaled_round p f (z v)⟩

/-- Convergence of every input on the finite node set implies convergence of the projective convolution. -/
theorem tendsto_projective_conv_nodes {y : ℕ → OnePoint K → DigitFiltration M} {z : OnePoint K → DigitFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => projectiveConv p N (y f) s) atTop (𝓝 (projectiveConv p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => dist_projective_conv_le p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v hv => tendsto_iff_dist_tendsto_zero.1 (h v hv)

/-- The projective convolutions of normalized rounded inputs converge to the convolution of the original inputs. -/
theorem tendsto_conv_scaled_round (z : OnePoint K → DigitFiltration M) (s : OnePoint K) :
    Tendsto (fun f => projectiveConv p N (fun v => scaledRound p f (z v)) s) atTop (𝓝 (projectiveConv p N z s)) :=
  tendsto_projective_conv_nodes p N (fun v _ => tendsto_scaled_round p (z v)) s

end

section

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] {α : Type*} {l : Filter α}

theorem cone_smul_left_cancel {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendsto_cone_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (continuous_cone_smul.tendsto _).comp (hc.prodMk_nhds hx)

theorem tendsto_box [CompleteCAT0Space X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h := @continuous_cone_box X _ _ _
  simpa only [Function.comp_def] using (h.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cone

/-- Approximations obtained by flooring a nonnegative real at prime power precision converge to the original number. -/
theorem tendsto_nnreal_floor_div_prime_pow (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (tendsto_prime_pow_atTop p)

variable {M : RankedSubspaceSystem.{0} K}


end

end ConvolutionApproximation

section

open ConvolutionApproximation
open IndexedConvolution (nodeEnumeration node_at_mem sum_node_at_eq_finset_sum tendsto_scaled_round)
variable [Infinite K] {M : RankedSubspaceSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) (s : OnePoint K)

/-- The norm of a convolution cannot decrease under the specified morphism of ranked subspace systems. -/
theorem norm_conv_le_norm_conv_map {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (s') :
    radialNorm (projectiveConv p N z s) ≤ radialNorm (projectiveConv p N (fun v => d.actOnFiltration2 (z v)) s') := by
  refine le_of_tendsto_of_tendsto' ((tendsto_conv_scaled_round p N z s).dist tendsto_const_nhds) ((tendsto_projective_conv_nodes p N
    (fun v _ => (d.lipschitz_filtration_morphism.continuous.tendsto _).comp (tendsto_scaled_round p (z v))) s').dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := exists_model_scaled_round p N f z
  obtain ⟨D', hD'⟩ := exists_model_of_scaled_integral p N f (y := fun v => d.actOnFiltration2 (scaledRound p f (z v))) fun v _ =>
    ⟨p ^ f * f, by
      rw [← d.filtration_morphism_smul]
      obtain ⟨h1, h2, h3⟩ := integral_smul_scaled_round p f (z v)
      refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [RankPreservingSubspaceMorphism.filtration_action_step2]
      · simp_all
      · rw [h2, d.image_top_eq_top]
      · rw [h3, d.morphism_image_bot]⟩
  have h := generated_fiber_norm_le_of_map d D D' (hD'.g.trans hD.g.symm)
      (fun v => by rw [hD'.z, hD.z, d.filtration_morphism_smul])
    _ _ (projective_coordinates_ne_zero (inverseIterate p f s)) (projective_coordinates_ne_zero (inverseIterate p f s'))
  rw [hD.fib, hD'.fib, radial_norm_smul, radial_norm_smul] at h
  exact le_of_mul_le_mul_left h (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (prime_pow_nnreal_ne_zero p f)))

/-- Compatibility with a fixed opposite pair is preserved by projective convolution of compatible inputs. -/
theorem compatible_projective_conv {n n' : DigitFiltration M} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration n n' (z v)) :
    ValuedFiltration.IsSplitAlongFiltration n n' (projectiveConv p N z s) := fun a => by
  have := hn.split_elements_form_closed_sublattice
  refine (ValuedFiltration.isClosed_filtrations_with_steps_in this.2.2.2.2).mem_of_tendsto (tendsto_conv_scaled_round p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := exists_model_scaled_round p N f z
  have hc := prime_pow_nnreal_ne_zero p f
  rw [← inv_smul_smul₀ hc (projectiveConv p N _ s), ← hD.fib, smul_filtration_step (inv_ne_zero hc)]
  refine generated_fiber_mem_parallel_set n n' hn D (fun v c => ?_) _ (projective_coordinates_ne_zero _) _
  rw [hD.z, smul_filtration_step hc]
  exact scaled_round_step_mem p (𝒟 := {S | IsSplitElement n n' S}) this.2.1 this.1 (hk _ (node_at_mem N v)) f _

private theorem neg_comp_neg_admissible {φ : ℝ → ℝ} (h : ValuedFiltration.IsAdmissibleReindexing φ) : ValuedFiltration.IsAdmissibleReindexing fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.polynomial_growth_bound.imp fun _ hC a =>
      by grind⟩

private theorem floor_admissible_reindex : ValuedFiltration.IsAdmissibleReindexing fun a : ℝ => (⌊a⌋ : ℝ) := by
  simpa using ValuedFiltration.FiltrationMetricGeometry.is_admissible_reindexing_affine_floor one_pos 0

private theorem discretize_levels_eq_comp_floor (x : DigitFiltration M) : x.discretizeLevels 1 0 one_pos = ValuedFiltration.comp _ floor_admissible_reindex x := by
  simpa only [zero_add, sub_zero, div_one, one_mul] using
    ValuedFiltration.FiltrationMetricGeometry.discretize_levels_eq_comp_floor (θ := 0) one_pos
      (ValuedFiltration.FiltrationMetricGeometry.is_admissible_reindexing_affine_floor one_pos 0) x

private theorem prime_pow_double_mul_div (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  rw [pow_add]
  field_simp

/-- A common compatible filtration weighted separately at each node contributes its total weight to the convolution. -/
theorem projective_conv_box_smul_common {n n' : DigitFiltration M} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    projectiveConv p N (fun v => z v ⊞₂ a v • n) s = projectiveConv p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have key : ∀ f (m : OnePoint K → ℕ), projectiveConv p N (fun v => scaledRound p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaledRound p f n) s =
      projectiveConv p N (fun v => scaledRound p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • scaledRound p f n := by
    intro f m
    have l₁ := FiltrationUltralimitTheory.is_admissible_reindexing_mul_nonneg ((p : ℝ≥0) ^ f)
    have l₂ := FiltrationUltralimitTheory.is_admissible_reindexing_clamp ((p ^ f * f : ℕ) : ℝ≥0)
    have e : (p : ℝ≥0) ^ f • scaledRound p f n = ValuedFiltration.comp _ floor_admissible_reindex (ValuedFiltration.comp _ l₂ (ValuedFiltration.comp _ l₁ n)) := by
      rw [smul_scaled_round_eq_round, truncateToIntegralFiltration, discretize_levels_eq_comp_floor, ValuedFiltration.truncate_range_eq_comp_clamp _ l₂, ValuedFiltration.filtration_smul_eq_comp_mul _ l₁]
    have o₁ := hn.comp _ l₁ (neg_comp_neg_admissible l₁)
    have o₂ := o₁.comp _ l₂ (neg_comp_neg_admissible l₂)
    have opposite_pairs := o₂.comp _ floor_admissible_reindex (neg_comp_neg_admissible floor_admissible_reindex)
    rw [← e] at opposite_pairs
    let c : IntegralOppositePair M := ⟨_, _, p ^ f * f, opposite_pairs, integral_smul_scaled_round p f n⟩
    have sub : ∀ S, IsSplitElement n n' S → IsSplitElement c.z c.z' S := fun S hS => by
      show IsSplitElement ((p : ℝ≥0) ^ f • scaledRound p f n) _ S
      rw [e]
      exact o₂.is_split_element_comp_reflect _ _ (neg_comp_neg_admissible floor_admissible_reindex)
        (o₁.is_split_element_comp_reflect _ _ (neg_comp_neg_admissible l₂) (hn.is_split_element_comp_reflect _ _ (neg_comp_neg_admissible l₁) hS))
    have hSecondCoordinateFormula : ∀ v, (p : ℝ≥0) ^ (f + f) • (scaledRound p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaledRound p f n) =
        (p : ℝ≥0) ^ (f + f) • scaledRound p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
      rw [smul_box_distrib, smul_smul, smul_smul, prime_pow_double_mul_div]
    obtain ⟨D, hD⟩ := exists_model_of_scaled_integral p N (f + f) (y := fun v => scaledRound p f (z v)) fun v _ =>
      ⟨_, by rw [pow_add, mul_smul]
             simpa only [Nat.cast_pow] using (integral_smul_scaled_round p f (z v)).smul (p ^ f)⟩
    obtain ⟨D', hD'⟩ := exists_model_of_scaled_integral p N (f + f)
      (y := fun v => scaledRound p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • scaledRound p f n) fun v _ =>
      ⟨_, by rw [hSecondCoordinateFormula, pow_add, mul_smul]
             simpa only [Nat.cast_pow] using ((integral_smul_scaled_round p f (z v)).smul
          (p ^ f)).box ((integral_smul_scaled_round p f n).smul (m v))⟩
    have box := generated_fiber_box_scaled_direction c D D' (hD'.g.trans hD.g.symm)
      (fun v => by rw [hD.z v]
                   exact c.opposite_pairs.is_split_along_smul (scaled_round_step_mem p (𝒟 := {S | IsSplitElement c.z c.z' S}) opposite_pairs.split_elements_form_closed_sublattice.2.1
          opposite_pairs.split_elements_form_closed_sublattice.1 (fun b => sub _ (hk _ (node_at_mem N v) b)) f) _)
      (fun v => m (nodeEnumeration N v)) (fun v => by rw [hD'.z v, hD.z v]
                                                      exact hSecondCoordinateFormula _) _
          (projective_coordinates_ne_zero (inverseIterate p (f + f) s))
    rw [hD'.fib, hD.fib] at box
    refine cone_smul_left_cancel (prime_pow_nnreal_ne_zero p (f + f)) ?_
    rw [box, smul_box_distrib, smul_smul, smul_smul, Nat.cast_sum, (sum_node_at_eq_finset_sum N fun w =>
        (m w : ℝ≥0)), ← sum_div, prime_pow_double_mul_div]
  exact tendsto_nhds_unique (tendsto_projective_conv_nodes p N (fun v _ => tendsto_box
    (tendsto_scaled_round p (z v)) (tendsto_cone_smul (tendsto_nnreal_floor_div_prime_pow p (a v)) (tendsto_scaled_round p n))) s) ((tendsto_box (tendsto_conv_scaled_round p N z s) (tendsto_cone_smul
    (tendsto_finsetSum N fun v _ => tendsto_nnreal_floor_div_prime_pow p (a v)) (tendsto_scaled_round p n))).congr fun f => (key f _).symm)

/-- Every step of a scaled rounded divisor model is generated by the family generating the original node steps. -/
private theorem model_steps_generated {𝒱 : Set (DigitSubspace M)} {y : OnePoint K → DigitFiltration M}
    (hy : ∀ v ∈ N, ∀ a, IsGeneratedSubspace 𝒱 Unit ((y v).step a)) {f : ℕ} {D : DivisorFiltrationData M N.card}
        (hD : IsConvolutionModel p N f (fun v => scaledRound p f (y v)) D) v (a : ℝ) :
    IsGeneratedSubspace 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, smul_filtration_step (prime_pow_nnreal_ne_zero p f)]
  exact scaled_round_step_mem p (𝒟 := {S | IsGeneratedSubspace 𝒱 Unit S}) (IsGeneratedSubspace.top Unit) (IsGeneratedSubspace.bot Unit)
    (hy _ (node_at_mem N v)) f _

/-- For independently generated families of steps, projective convolution distributes over pointwise box addition. -/
theorem projective_conv_box_of_indep {𝒰 𝒰' : Set (DigitSubspace M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, IsGeneratedSubspace 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, IsGeneratedSubspace 𝒰' Unit ((z' v).step a)) :
    projectiveConv p N (fun v => z v ⊞₂ z' v) s = projectiveConv p N z s ⊞₂ projectiveConv p N z' s := by
  refine tendsto_nhds_unique (tendsto_projective_conv_nodes p N (fun v _ => tendsto_box (tendsto_scaled_round p (z v))
      (tendsto_scaled_round p (z' v))) s) ((tendsto_box (tendsto_conv_scaled_round p N z s) (tendsto_conv_scaled_round p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := exists_model_scaled_round p N f z
  obtain ⟨E', hE'⟩ := exists_model_scaled_round p N f z'
  obtain ⟨E'', hE''⟩ := exists_model_of_scaled_integral p N f
      (y := fun v => scaledRound p f (z v) ⊞₂ scaledRound p f (z' v)) fun v _ =>
    ⟨_, by rw [smul_box_distrib]
           exact (integral_smul_scaled_round p f (z v)).box (integral_smul_scaled_round p f (z' v))⟩
  have sum := add h E E' E'' (model_steps_generated p N hz hE) (model_steps_generated p N hz' hE')
    ⟨hE'.g.trans hE.g.symm, hE''.g.trans hE.g.symm⟩ (fun v => by rw [hE''.z, hE.z, hE'.z, smul_box_distrib])
    _ (projective_coordinates_ne_zero (inverseIterate p f s))
  rw [hE''.fib, hE.fib, hE'.fib, ← smul_box_distrib] at sum
  exact (cone_smul_left_cancel (prime_pow_nnreal_ne_zero p f) sum).symm

end

section

variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

open Classical in
structure IsProjectiveFiltrationFamily (L : OnePoint K → DigitFiltration M) : Prop where
  opposite_pairs : ∀ s s', s ≠ s' → ValuedFiltration.IsOppositeFiltration (L (primePointEmbedding p s)) (L (primePointEmbedding p s'))
  conv_triple_eq_self : ∀ s, projectiveConv p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L
    (primePointEmbedding p s) = L (primePointEmbedding p s)
/-- The filtration is compatible with all three pairs of sections indexed by zero, one and infinity. -/
def IsTripleCompatible (L : OnePoint K → DigitFiltration M) (y : DigitFiltration M) : Prop :=
  ValuedFiltration.IsSplitAlongFiltration (L (0 : K)) (L (1 : K)) y ∧ ValuedFiltration.IsSplitAlongFiltration (L (0 : K)) (L OnePoint.infty) y ∧
    ValuedFiltration.IsSplitAlongFiltration (L (1 : K)) (L OnePoint.infty) y
/-- Every section indexed by a prime-field projective point has a distribution with zero mass at every singleton. -/
def HasAtomlessPrimeLaws (L : OnePoint K → DigitFiltration M) : Prop := ∀ s a, (L (primePointEmbedding p s)).slopeMeasure {a} = 0

end

namespace ConvolutionFunctoriality

section

variable [Infinite K] {M : RankedSubspaceSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (s : OnePoint K)

/-- A stepwise filtration inequality under a subspace morphism persists after integral rounding. -/
theorem map_round_step_le {M' : RankedSubspaceSystem.{0} K} (π : RankContractingSubspaceMap M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((truncateToIntegralFiltration R x).step a) ≤ (truncateToIntegralFiltration R y).step a := by
  simp [truncateToIntegralFiltration, step_truncate_range]
  split_ifs <;> simp [h, π.subspace_hom_app_bot]

theorem lax {M' : RankedSubspaceSystem.{0} K} (π : RankContractingSubspaceMap M M') (z' : OnePoint K → DigitFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((projectiveConv p N z s).step a) ≤ (projectiveConv p N z' s).step a :=
  ValuedFiltration.step_map_le_of_tendsto (π.app Unit).monotone (fun _ _ h => π.nonexpansive h) (tendsto_conv_approx p N z s)
    (tendsto_conv_approx p N z' s) (fun f b => by
      have hf := IndexedConvolution.level_scale_ne_zero (IsAdmissibleReindexing.frobeniusAction K p) f
      simp [convApprox, smul_filtration_step (inv_ne_zero hf)]
      refine π.app_generated_fiber_step_le _ _ rfl (fun v c => ?_) (projective_coordinates_ne_zero _) _
      classical
      obtain ⟨w, hw, hwv⟩ := mem_image.1 ((N.image _).equivFin.symm v).2
      refine map_round_step_le π (fun a => ?_) _ c
      simp [smul_filtration_step hf]
      rw [← hwv, IsAdmissibleReindexing.up_apply_inverse_iterate]
      simp_all) a

/-- Equality in the indicator pairing bound makes restriction to the indicated subspace commute with convolution. -/
theorem conv_restrict_eq_of_pairing_le (A : DigitSubspace M) (hA : conePairing (unitStep A) (projectiveConv p N z s) ≤ ∑ v ∈ N, conePairing (unitStep A) (z v)) :
    projectiveConv p N (fun v => restrictFiltrationToInterval A ⊥ bot_le (z v)) s = restrictFiltrationToInterval A ⊥ bot_le (projectiveConv p N z s) := by
  refine ValuedFiltration.eq_of_filtration_le_of_moment_ge (fun a => ?_)
    (by simpa only [degree_projective_conv, interval_filtration_mean_eq_pairing_sub, unit_step_bot_eq_zero, cone_pairing_zero_left, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := exists_subspace_inclusion_rank_map A
  have e : ∀ T, transportData A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := interval_subspace_order_map_surjective A ⊥ bot_le Unit T
    rw [hπ Unit, coordinate_product_unit_const, restrict_subspace_inf_left]
  rw [restrict_filtration_step, ← e ((projectiveConv p N _ s).step a)]
  exact (transportData A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [restrict_filtration_step, hπ Unit]
                                      simp) a)

/-- A shared support radius for the inputs yields a convolution support radius multiplied by the number of nodes. -/
theorem conv_support_card_mul {R : ℝ} (hz : ∀ v ∈ N, (z v).HasPrimeSupportInClosedInterval R) : (projectiveConv p N z s).HasPrimeSupportInClosedInterval (N.card * R) := by
  have hc := fun c => by
    simpa only [ValuedFiltration.translate_zero_eq_const, projective_conv_zero, sum_const, nsmul_eq_mul]
      using projective_conv_shift p N (fun _ => (0 : DigitFiltration M)) s fun _ => c
  refine ValuedFiltration.bounded_support_iff_const_bounds.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using projective_conv_step_mono p N _ z s (fun v hv => (ValuedFiltration.bounded_support_iff_const_bounds.1 (hz v hv)).1) a
  · simpa only [hc] using projective_conv_step_mono p N z _ s (fun v hv => (ValuedFiltration.bounded_support_iff_const_bounds.1 (hz v hv)).2) a

/-- For bounded inputs the squared discrepancy between quotient and convolution is controlled by the support, input norms and kernel rank. -/
theorem dist_sq_quotient_conv_le {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).HasPrimeSupportInClosedInterval R) (O : DigitSubspace M) :
    dist (restrictFiltrationToInterval ⊤ O le_top (projectiveConv p N z s)) (projectiveConv p N (fun v => restrictFiltrationToInterval ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, radialNorm (z v)) * √(subspaceRank O) := by
  obtain ⟨π, hπ⟩ := exists_rank_map_to_quotient O
  have hd := ValuedFiltration.dist_sq_le_radius_mul_moment_sub (restrict_preserves_support ⊤ O le_top (conv_support_card_mul p N z s hz))
    (conv_support_card_mul p N _ s fun v statusFlagWeight => restrict_preserves_support ⊤ O le_top (hz v statusFlagWeight)) fun a => by
      rw [restrict_filtration_step, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by aesop) a
  simp only [degree_projective_conv, interval_filtration_mean_eq_pairing_sub, ValuedFiltration.pairing_unit_step_top_eq_moment, sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, conePairing (unitStep O) (z v) ≤ radialNorm (unitStep O) * ∑ v ∈ N, radialNorm (z v) := by
    rw [← sum_neg_distrib, mul_sum]
    exact sum_le_sum fun v _ => (neg_le_abs _).trans (abs_cone_pairing_le_mul_norm _ _)
  have hD : ∑ v ∈ N, (z v).slopeMoment - ∑ v ∈ N, conePairing (unitStep O) (z v) - (∑ v ∈ N, (z v).slopeMoment -
      conePairing (unitStep O) (projectiveConv p N z s)) ≤ (2 * ∑ v ∈ N, radialNorm (z v)) * radialNorm (unitStep O) := by
    linarith [(le_abs_self _).trans (abs_cone_pairing_le_mul_norm (unitStep O) (projectiveConv p N z s)),
      mul_le_mul_of_nonneg_left (norm_projective_conv_le_sum p N z s) (radial_norm_nonneg (unitStep O))]
  have hO : radialNorm (unitStep O) = √(subspaceRank O) := by
    rw [← Real.sqrt_sq (radial_norm_nonneg _), ValuedFiltration.radial_norm_unit_step_sq]
    rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring))

/-- A finite family of filtrations can be truncated at a common radius with arbitrarily small total distance. -/
theorem exists_truncation_sum_dist_lt {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).truncateRange A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => ValuedFiltration.tendsto_dist_truncate_nat (z v)).eventually
    (gt_mem_nhds (by simpa))).exists
  aesop

end

section

variable [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

/-- Inverse prime power scaling of all inputs can be transferred outside the convolution by transporting the nodes and evaluation point. -/
theorem conv_inv_prime_pow_smul [DecidableEq (OnePoint K)] {M : RankedSubspaceSystem.{0} K} (w : OnePoint K → DigitFiltration M) (e : ℕ) :
    projectiveConv p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • projectiveConv p (N.image (inverseIterate p e)) (fun v => w ((IsAdmissibleReindexing.frobeniusAction K p).up e v)) (inverseIterate p e s) := by
  have hq : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have h := projective_conv_frobenius p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp_all

/-- The normalized rounding error after truncation is bounded by the truncation distance plus the inverse scale times the square root of mass. -/
theorem dist_scaled_round_truncate_le {M : RankedSubspaceSystem.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • truncateToIntegralFiltration R (Q • x.truncateRange A)) ≤ dist x (x.truncateRange A) + (Q⁻¹ : ℝ≥0) * √M.totalValuation := by
  have hz :=
    ((bounded_support_truncate_range x A).smul Q).mono (by simpa)
  have hr : dist (Q • x.truncateRange A) (truncateToIntegralFiltration R (Q • x.truncateRange A)) ≤ √M.totalValuation := by
    simpa [truncateToIntegralFiltration, hz.truncate_range_eq_self_of_bounded, total_valuation_eq_total_mass] using ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) one_pos (Q • x.truncateRange A)
  have hd : dist (x.truncateRange A) (Q⁻¹ • truncateToIntegralFiltration R (Q • x.truncateRange A)) =
      ((Q⁻¹ : ℝ≥0) : ℝ) * dist (Q • x.truncateRange A) (truncateToIntegralFiltration R (Q • x.truncateRange A)) := by
    rw [← dist_scale_cone_points, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  exact (dist_triangle _ _ _).trans (by nlinarith)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{0} K} {M' : RankedSubspaceSystem.{0} K} {U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → DigitFiltration M'} {R : ℕ}

/-- Projective convolution preserves the filtration limit relation for uniformly integral input families. -/
theorem filtration_limit_conv_of_integral (hw : ∀ v ∈ N, ∀ i, IsBoundedIntegralFiltration (w v i) R) (hy : ∀ v ∈ N, IsFiltrationUltralimit U (w v) (y v)) :
    IsFiltrationUltralimit U (fun i => projectiveConv p N (fun v => w v i) s) (projectiveConv p N y s) := by
  have hyR := fun v statusFlagWeight => (hy v statusFlagWeight).scaled_grading_has_integral_cutoff (hw v statusFlagWeight)
  refine is_filtration_limit_of_step_eq fun a => ?_
  simp [(fun i => projective_conv_eq_rounded p N _ s fun v statusFlagWeight => hw v statusFlagWeight i), projective_conv_eq_rounded p N y s hyR]
  refine class_divisor_fiber_step (D := fun i => nodeDivisorData N (fun v => w v i) R) (D' := nodeDivisorData N y R) (fun _ => rfl) (fun _ => rfl)
    (fun v b => ?_) (projective_coordinates_ne_zero s) a
  let v₀ := (N.equivFin.symm v).1
  have hv : v₀ ∈ N := (N.equivFin.symm v).2
  change (U.inducedValuation fun i => (truncateToIntegralFiltration R (w v₀ i)).step b) = (truncateToIntegralFiltration R (y v₀)).step b
  have h (i : I) := (hw v₀ hv i).truncateToIntegralFiltration
  simpa only [h, (hyR v₀ hv).truncateToIntegralFiltration] using (hy v₀ hv).class_step_eq_of_integral (hw v₀ hv) b

theorem scalar_extension_compatibility {C : ℝ} (hC : ∀ i, (M i).totalValuation ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, IsUltrafilterTight 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IsBoundedIntegralFiltration (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common_truncation_radius N hx (half_pos hε)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have key : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √C ≤ ε / 2 := by
    rw [div_lt_iff₀ (half_pos hε)] at he
    rw [NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    bound
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => truncateToIntegralFiltration _ ((p : ℝ≥0) ^ e • (x v i).truncateRange A),
    fun v i => truncate_to_integral_is_bounded _ _, ?_⟩
  filter_upwards [hA] with i hi v statusFlagWeight
  refine (dist_scaled_round_truncate_le _ hQ (Nat.le_ceil _)).trans ?_
  linarith [hi v statusFlagWeight, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) (NNReal.coe_nonneg _)).trans key]

end

end ConvolutionFunctoriality

section

variable [Infinite K] {M : RankedSubspaceSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) (s : OnePoint K)

private theorem twice_card_mul_error_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- Passing to the associated graded system of a chain commutes with convolution when every chain member satisfies the pairing bound. -/
theorem chain_grade_projective_conv (C : M.FiniteSubspaceChain)
    (h : ∀ j, conePairing (unitStep (C.c j)) (projectiveConv p N z s) ≤ ∑ v ∈ N, conePairing (unitStep (C.c j)) (z v)) :
    C.associatedGradedFiltration (projectiveConv p N z s) = projectiveConv p N (fun v => C.associatedGradedFiltration (z v)) s := by
  obtain ⟨ρ, hρ⟩ := exists_chain_component_morphisms C
  have hm : ∀ x : M.F, (C.associatedGradedFiltration x).slopeMoment = x.slopeMoment := fun x => ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ x
  refine ValuedFiltration.eq_of_filtration_le_of_moment_ge (fun a => (hρ ((projectiveConv p N z s).step a) _).2 fun j => ?_) ?_
  · rw [← restrict_filtration_step, ← ConvolutionFunctoriality.conv_restrict_eq_of_pairing_le p N z s _ (h j.castSucc)]
    exact ConvolutionFunctoriality.lax p N _ s (ρ j) _ (fun v _ b => (hρ _ _).1 le_rfl j) a
  · simp [hm, degree_projective_conv]
/-- Quotienting by a sufficiently small rank subspace makes the discrepancy between quotient and convolution arbitrarily small. -/
theorem exists_small_rank_quotient_conv {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : DigitSubspace M, subspaceRank O ≤ δ →
    dist (projectiveConv p N (fun v => restrictFiltrationToInterval ⊤ O le_top (z v)) s) (restrictFiltrationToInterval ⊤ O le_top (projectiveConv p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := ConvolutionFunctoriality.exists_truncation_sum_dist_lt N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, radialNorm ((z v).truncateRange A))
  have hB : 0 ≤ B := by have := sum_nonneg fun v (_ : v ∈ N) => radial_norm_nonneg ((z v).truncateRange A)
                        positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hmid := (ConvolutionFunctoriality.dist_sq_quotient_conv_le p N _ s A.coe_nonneg
    (fun v _ => bounded_support_truncate_range (z v) A) O).trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))) hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h3 := (dist_interval_filtration_le ⊤ O le_top _ _).trans (dist_projective_conv_le p N (fun v => (z v).truncateRange A) z s)
  simp [dist_comm ((z _).truncateRange A)] at h3
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_projective_conv_le p N _ _ s).trans (sum_le_sum fun v _ => dist_interval_filtration_le ⊤ O le_top (z v) ((z v).truncateRange A))) ((dist_comm _ _).trans_le hmid) h3).trans (by linarith))
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{0} K} {M' : RankedSubspaceSystem.{0} K} (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).totalValuation ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
/-- Projective convolution preserves uniform tail control along the ultrafilter. -/
theorem uniform_tails_projective_conv (hx : ∀ v ∈ N, IsUltrafilterTight 𝒰 (x v)) : IsUltrafilterTight 𝒰 fun i => projectiveConv p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := exists_common_truncation_radius N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (ValuedFiltration.dist_truncate_le_twice_dist_of_bounded (ConvolutionFunctoriality.conv_support_card_mul p N _ s fun v _ => bounded_support_truncate_range (x v i) A)).trans ?_⟩
  have := (dist_projective_conv_le p N _ _ s).trans (sum_le_sum hi)
  rw [sum_const, nsmul_eq_mul] at this
  linarith [twice_card_mul_error_le hε N.card]
/-- Projective convolution commutes with ultralimits of filtration families satisfying uniform tail control. -/
theorem projective_conv_ultralimit (hx : ∀ v ∈ N, ValuedFiltration.IsUltrafilterTight 𝒰 (x v)) :
    projectiveConv p N (fun v => U.filtrationUltralimit (x v)) s = U.filtrationUltralimit fun i => projectiveConv p N (fun v => x v i) s := by
  have H {x : ∀ i, (M i).F} (hx : IsUltrafilterTight 𝒰 x) :=
    is_filtration_limit_iff_steps.2 fun a => (U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_step_eq hx a
  refine (eq_of_forall_dist_le fun ε hε => ?_).symm
  obtain ⟨e, R, w, hw, hLocalPairingEstimate⟩ := ConvolutionFunctoriality.scalar_extension_compatibility p N hC hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  have hScaledUniformTails : ∀ v, IsUltrafilterTight 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    uniform_tails_of_bounded_support (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      simpa using (integral_filtration_has_support (hw v i)).smul (((p : ℝ≥0) ^ e)⁻¹)
  choose y' hy' using fun v => IsUltrafilterTight.exists_filtration_ultralimit U hC (uniform_tails_of_bounded_support (R := R) fun i => by simpa using integral_filtration_has_support (hw v i))
  have ht := uniform_tails_projective_conv p N s hC x hx
  exact (dist_triangle _ _ _).trans ((add_le_add (IsFiltrationUltralimit.dist_le_of_near_minimizers hC ht
    (uniform_tails_projective_conv p N s hC _ fun v _ => hScaledUniformTails v) (H ht)
      (by
        classical
        simp [ConvolutionFunctoriality.conv_inv_prime_pow_smul]
        refine IsFiltrationUltralimit.smul ?_ (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))
        refine ConvolutionFunctoriality.filtration_limit_conv_of_integral p _ _ (w := fun v => w ((IsAdmissibleReindexing.frobeniusAction K p).up e v)) (R := R) ?_ ?_ <;>
          exact forall_mem_image.2 fun u hu => by simp [IsAdmissibleReindexing.up_apply_inverse_iterate, hw, hy']) (hLocalPairingEstimate.mono fun i hi => dist_conv_le_card_mul p N s hi))
    (dist_conv_le_card_mul p N s fun v hv => (dist_comm _ _).trans_le (IsFiltrationUltralimit.dist_le_of_near_minimizers hC (hx v hv) (hScaledUniformTails v) (H (hx v hv))
      ((hy' v).smul (inv_ne_zero (pow_ne_zero _ (NeZero.ne _)))) (hLocalPairingEstimate.mono fun i hi => hi v hv)))).trans (by linarith [twice_card_mul_error_le hε N.card]))
end Ultra
/-- A limiting chain grading built from steps of a filtration commutes with convolution under equality in its pairing bound. -/
theorem ultra_chain_grade_conv {I : Type} {𝒰 : Ultrafilter I} (C : I → M.FiniteSubspaceChain) {M' : RankedSubspaceSystem.{0} K}
    (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 (fun i => (C i).gradedTarget) M') {V : DigitFiltration M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : conePairing V (projectiveConv p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) :
    (U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).actOnFiltration2 (projectiveConv p N z s) =
      projectiveConv p N (fun v => (U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).actOnFiltration2 (z v)) s := by
  have hgr : ∀ i, (C i).inducedRankedMorphism.actOnFiltration2 (projectiveConv p N z s) = projectiveConv p N (fun v => (C i).inducedRankedMorphism.actOnFiltration2 (z v)) s := fun i =>
    chain_grade_projective_conv p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp [ValuedFiltration.pairing_unit_step_top_eq_moment, degree_projective_conv]
      · simp [unit_step_bot_eq_zero]
      · exact ValuedFiltration.step_pairing_le_sum_of_moment_eq N (fun a => by simpa only [cone_pairing_comm] using sum_pairing_le_projective_conv p N z s (unitStep (V.step a))) (degree_projective_conv p N z s) h t
  rw [LatticeUltralimit.induced_morphism_filtration_eq U _ (projectiveConv p N z s), funext hgr, ← projective_conv_ultralimit p N s U (fun i => by
    have hlg := (C i).inducedRankedMorphism.preserves_subspace_rank Unit ⊤
    rw [(C i).inducedRankedMorphism.image_top_eq_top Unit] at hlg
    exact hlg.le) (fun v i => (C i).inducedRankedMorphism.actOnFiltration2 (z v))
    fun v _ => LatticeUltralimit.ultrafilter_bounded_morphism_filtration (𝒰 := 𝒰) (fun i => (C i).inducedRankedMorphism) (z v)]
  exact projective_conv_congr_nodes p N _ _ s fun v _ => (LatticeUltralimit.induced_morphism_filtration_eq U _ (z v)).symm

end

namespace ProjectiveInterpolation

section

open Matrix
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}
theorem line_form_map (l : OnePoint k) (x y : k[X]) :
    fiberEquationPolynomial (l.map φ) (x.map φ) (y.map φ) = (fiberEquationPolynomial l x y).map φ := by
  cases l <;> simp [fiberEquationPolynomial, map_sub]
theorem projective_order_map (b : OnePoint k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (b.map φ) D (q.map φ) = projectiveVanishingOrder b D q := by
  cases b <;> simp [projectiveVanishingOrder, ← eq_rootMultiplicity_map φ.injective]
/-- Field extension preserves the polynomial section conditions with doubled multiplicities. -/
theorem even_section_map {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]}
    (h : SatisfiesNodeMultiplicityBounds n N b l D x y) :
    SatisfiesNodeMultiplicityBounds n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) :=
  ⟨by simpa using h.1, by simpa using h.2.1, fun v hv => by rw [line_form_map, projective_order_map, Polynomial.map_eq_zero]
                                                            exact h.2.2 v hv⟩
theorem even_node_product_map (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    finiteNodeMultiplicityProduct n N (fun v => (b v).map φ) = (finiteNodeMultiplicityProduct n N b).map φ := by
  rw [finiteNodeMultiplicityProduct, finiteNodeMultiplicityProduct, Polynomial.map_prod]
  exact prod_congr rfl fun v _ => by cases b v <;> simp
/-- After field extension every coprime pair has score bounded by the original maximum for doubled weights. -/
theorem score_map_le_base_maximum {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsOptimalProjectivePolynomialPair (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    nodePairingScore (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤
      projectiveDiagonalNodeScore (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ :=
    exists_even_section_splitting n N (id : OnePoint k → OnePoint k) id (Set.injOn_id _)
  obtain ⟨f0, g0, h0, h0'⟩ := exists_maximizer_nonneg_of_even (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f0 g0 h0.1
  have hk := score_dichotomy_of_split (Set.injOn_id _) hG hs hs' hd h.1
  have hinj : Set.InjOn (fun v : OnePoint k => v.map φ) N :=
    fun u _ v _ e => Option.map_injective φ.injective e
  have hd' : x.map φ * y'.map φ - y.map φ * x'.map φ = finiteNodeMultiplicityProduct n N (fun v => (id v).map φ) := by
    rw [even_node_product_map, ← hd]
    simp
  have hk' := score_dichotomy_of_split hinj hG (even_section_map φ hs) (even_section_map φ hs') hd' h'
  simp [projectiveDiagonalNodeScore] at *
  by_cases e : f * y = g * x <;> by_cases e' : f' * y.map φ = g' * x.map φ
  all_goals first | have := hk.1 e | have := hk.2 e
  all_goals first | have := hk'.1 e' | have := hk'.2 e'
  all_goals omega
theorem score_reindex_equiv_fin (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    nodePairingScore (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = nodePairingScore a N b l f g := by
  rw [nodePairingScore, nodePairingScore, Equiv.sum_comp N.equivFin.symm fun v : N => valuation_node_pairing_bound (a v) (b v) (l v) f g,
    sum_coe_sort N fun v => valuation_node_pairing_bound (a v) (b v) (l v) f g]
variable [DecidableEq k']
/-- A finite projective line embedded in an infinite field admits simultaneous affine coordinates after a single Möbius transformation. -/
theorem exists_mobius_affine_coordinates [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ : ∃ c : k', ∀ a, φ a - c ≠ 0 := by
    by_contra! h
    have := Finite.of_surjective φ fun c => (h c).imp fun a e => (sub_eq_zero.1 e)
    exact not_finite k'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp),
    fun v => v.elim 0 fun a => (φ a - c)⁻¹, fun v => ?_⟩
  cases v with
  | infty => simp [OnePoint.smul_some_eq_ite]
  | coe a =>
    simp [OnePoint.smul_some_eq_ite]
    grind
/-- Transporting nodes by a projective coordinate change and extending the field preserves the maximal score and realizes the transported maximizing map. -/
theorem exists_transported_maximizer {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : IsOptimalProjectivePolynomialPair (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      nodePairingScore (fun v => 2 * n v) N b (fun v => v.map φ) F G = projectiveDiagonalNodeScore (fun v => 2 * n v) N f g ∧
      (∀ s, evalProjectivePolynomialPair F G (b s) = (evalProjectivePolynomialPair f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        nodePairingScore (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤
          projectiveDiagonalNodeScore (fun v => 2 * n v) N f g := by
  obtain ⟨hActionCompatibility, rayClassCharacterData⟩ := score_and_map_field_extension φ (fun v => 2 * n v) N id id f g
  obtain ⟨hcop, profile_gap_bounds, hlv⟩ :=
    score_and_map_source_transform γ (fun v => 2 * n v) N b (fun v : OnePoint k => v.map φ) (by simpa using h.1.map (mapRingHom φ))
  refine ⟨_, _, hcop, by aesop, fun s => by simp_all, fun F' G' hFG => ?_⟩
  obtain ⟨hTransformedCoprime, hInverseTransformScore, -⟩ := score_and_map_source_transform γ⁻¹ (fun v => 2 * n v) N
    (fun v : OnePoint k => v.map φ) (fun v => v.map φ) hFG
  rw [show (fun v : OnePoint k => γ⁻¹ • v.map φ) = b from
    funext fun v => by rw [← hb, inv_smul_smul]] at hInverseTransformScore
  exact hInverseTransformScore ▸ score_map_le_base_maximum φ h hTransformedCoprime

end

section

open Matrix
variable {M : RankedSubspaceSystem.{0} K}

/-- Shows that scaling a section S.projectiveOrbitFiltration l by an even integer 2 * n yields a (2 * n * m)-integral element. -/
theorem isIntegral_even_smul_section {S : SpecialLinearFiltrationAction M} {m : ℕ} (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) (n : ℕ) (l : OnePoint K) :
    IsBoundedIntegralFiltration (((2 * n : ℕ) : ℝ≥0) • S.projectiveOrbitFiltration l) (2 * n * m) := by
  rw [SpecialLinearFiltrationAction.projectiveOrbitFiltration, ← unit_filtration_action_smul]
  obtain ⟨hint, htop, hbot⟩ := hS.scaled_grading_has_integral_cutoff n
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [unit_filtration_action_step]
  · simp_all
  · rw [htop]
    exact eq_of_le_of_rank_ge le_top (rank_unit_subspace_image _ _).ge
  · rw [hbot, Sub.endomorphism_image_bot]

/-- Proves that the norm of S.projectiveOrbitFiltration l is independent of the point l and equals the base norm. -/
theorem norm_section_eq_base (S : SpecialLinearFiltrationAction M) (l : OnePoint K) : radialNorm (S.projectiveOrbitFiltration l) = radialNorm S.toIntegerProjectionGrading.gradingFiltration := by
  have h := unit_action_preserves_pairing (S.ρ (sl2ProjectiveSection l)) S.toIntegerProjectionGrading.gradingFiltration S.toIntegerProjectionGrading.gradingFiltration
  rw [cone_pairing_self, cone_pairing_self] at h
  exact (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

/-- Expresses a rational-map convolution as a divisor evaluation after transporting by a Möbius transformation γ. -/
theorem conv_eq_divisor_eval_of_mobius [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = primePointEmbedding p v) (z : OnePoint K → DigitFiltration M)
    (D : DivisorFiltrationData M C.card) (hg : ∀ v, D.g v = projectiveChartMatrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (primePointEmbedding p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    projectiveConv p (C.map (primePointEmbedding p)) z (primePointEmbedding p s) = D.divisorFiltration.evaluationFiber (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • primePointEmbedding (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := projective_conv_gl_action (p := p) (N := (C.map (primePointEmbedding p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp [image_image, Function.comp_def, smul_inv_smul, hb] at key
  rw [key, projective_conv_eq_divisor_fiber (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨v, statusFlagWeight, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, statusFlagWeight⟩, by simp_all⟩
    aesop
  · simp [DivisorFiltrationData.windowLogLinearForm, hg, projectiveChartMatrix, toRealCoordinates]
  simp_all

/-- Packages an injective map b and an R-integral family z on C into a divisor-data structure. -/
theorem exists_integral_divisor_data (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → DigitFiltration M) (hz : ∀ v ∈ C, ∃ R, IsBoundedIntegralFiltration (z (primePointEmbedding p v)) R) : ∃ D : DivisorFiltrationData M C.card,
      (∀ v, D.g v = projectiveChartMatrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (primePointEmbedding p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => projectiveChartMatrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (primePointEmbedding p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [projectiveChartMatrix]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [projectiveChartMatrix] using h.symm

/-- Splits the rational-map convolution of an even-weighted section box-sum with integral elements. -/
theorem conv_even_smul_box_eq_of_integral {S : SpecialLinearFiltrationAction M} {m : ℕ} (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (hMaximizingPair : IsOptimalProjectivePolynomialPair (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → DigitFiltration M} (int : ∀ v ∈ C, ∃ R, IsBoundedIntegralFiltration (z (primePointEmbedding p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.IsEndomorphismStable ((z (primePointEmbedding p v)).step a))
    (hz : ∀ v ∈ C, z' (primePointEmbedding p v) = ((2 * n v : ℕ) : ℝ≥0) • S.projectiveOrbitFiltration (primePointEmbedding p v) ⊞₂ z (primePointEmbedding p v)) (s : OnePoint (ZMod p)) :
    projectiveConv p (C.map (primePointEmbedding p)) z' (primePointEmbedding p s) = ((projectiveDiagonalNodeScore (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.projectiveOrbitFiltration (primePointEmbedding p (evalProjectivePolynomialPair f g s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) z (primePointEmbedding p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_mobius_affine_coordinates (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = primePointEmbedding p v := hb
  have hAffineNodesInjective : Function.Injective b := fun v w h => (primePointEmbedding p).injective (by rw [← hb', ← hb', h])
  obtain ⟨D, hg, hDivisorNodeValues⟩ := exists_integral_divisor_data p C hAffineNodesInjective z int
  obtain ⟨D', hg', hTargetDivisorNodeValues⟩ := exists_integral_divisor_data p C hAffineNodesInjective z' fun v hv => by
    obtain ⟨R, hR⟩ := int v hv
    rw [hz v hv]
    exact ⟨_, (isIntegral_even_smul_section hS (n v) _).box hR⟩
  have := fun F' G' => score_reindex_equiv_fin (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  obtain ⟨F, G, hFG, profile_gap_bounds, rayClassCharacterData, hScoreMaximal⟩ :=
    exists_transported_maximizer (algebraMap (ZMod p) K) hMaximizingPair γ (fun v => (b v : OnePoint K)) hb
  have hPrimePointMap : ∀ v, primePointEmbedding (K := K) p v = v.map (algebraMap (ZMod p) K) := by simp_all
  rw [conv_eq_divisor_eval_of_mobius p C hb' z' D' hg' hTargetDivisorNodeValues s, conv_eq_divisor_eval_of_mobius p C hb' z D hg hDivisorNodeValues s, (SpecialLinearFiltrationAction.fiber_eq_box_of_maximizer S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by simp_all)
    (fun v a => by simp_all)
    (fun v => by simp_all) hFG
    (fun f' g' h => by simp_all) (b s)), this, profile_gap_bounds, rayClassCharacterData, hPrimePointMap]

end

section

variable {M : RankedSubspaceSystem.{0} K}

/-- Shows that box addition x ⊞₂ · is 1-Lipschitz in its second argument. -/
theorem dist_box_right_le (x y y' : DigitFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using dist_box_le_sum_dist x y x y'

/-- Shows that rounding a nonzero scalar multiple of y preserves the step-stability predicate of S. -/
theorem step_round_smul_preserves_stable {S : GradedRootOperators M} {y : DigitFiltration M} (hy : ∀ a, S.IsEndomorphismStable (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.IsEndomorphismStable ((truncateToIntegralFiltration R (c • y)).step a) := by
  simp [truncateToIntegralFiltration, step_truncate_range]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · rw [smul_filtration_step hc]
    simp_all
  · exact ⟨fun _ => (Sub.endomorphism_image_bot _).le, fun _ => ⟨(Sub.endomorphism_image_bot _).le, (Sub.endomorphism_image_bot _).le⟩⟩

/-- Integer rounding eventually has error at most the unit-mesh bound plus one. -/
theorem eventually_dist_round_le (z : DigitFiltration M) : ∀ᶠ R : ℕ in atTop, dist (truncateToIntegralFiltration R z) z ≤ √M.totalValuation + 1 := by
  filter_upwards [(ValuedFiltration.tendsto_dist_truncate_nat z).eventually (gt_mem_nhds one_pos)] with R hR
  have h := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) one_pos (z.truncateRange R)
  simp at h
  rw [dist_comm] at h
  exact (dist_triangle _ (z.truncateRange R) _).trans (add_le_add h ((dist_comm _ _).trans_lt hR).le)

variable (p : ℕ) [Fact p.Prime]

/-- Shows that the even-floor weight wt p ω e v approximates p ^ e * ω v within error 2. -/
theorem abs_pow_mul_sub_wt_le_two (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  grind

/-- Proves convergence of rescaled rational-map weighted points to the limit weight applied to the limit point. -/
theorem tendsto_rescaled_rational_weight_smul {X : Type*} [MetricSpace X] [MetricCone X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, radialNorm (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (hMaximizingPair : ∀ e, IsOptimalProjectivePolynomialPair (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((projectiveDiagonalNodeScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (evalProjectivePolynomialPair (f e) (g e) s)) atTop (𝓝 (limitScore C ω • x (limitPointMap C ω s))) := by
  obtain ⟨scaledMidpointDistance, val⟩ := maximizer_limit_spec C ω f g hMaximizingPair
  have dampTransferAlongProduct : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((projectiveDiagonalNodeScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (limitScore C ω)) := by
    have h := scaledMidpointDistance.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (limitScore C ω).coe_nonneg] at h
    refine NNReal.tendsto_coe.1 (h.congr fun e => ?_)
    have cast (n : ℤ) : (n.toNat : ℝ) = max (n : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max n
    simp [cast]
    rw [mul_comm, ← div_eq_mul_inv, ← max_div_div_right (by positivity), zero_div]
  rcases eq_zero_or_pos (limitScore C ω) with h0 | h0
  · rw [h0, zero_smul_cone_point, tendsto_iff_dist_tendsto_zero]
    rw [h0] at dampTransferAlongProduct
    have := (NNReal.tendsto_coe.2 dampTransferAlongProduct).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = radialNorm _
    rw [radial_norm_smul, hx]
  · refine ((continuous_cone_smul.tendsto _).comp
        (dampTransferAlongProduct.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp_all

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SpecialLinearFiltrationAction M} {m : ℕ} (hS : S.toIntegerProjectionGrading.HasBoundedGradeSupport m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → DigitFiltration M}
      (hy : ∀ v ∈ C, ∀ a, S.IsEndomorphismStable ((y (primePointEmbedding p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (primePointEmbedding p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

/-- Quantitative level-e distance bound for pulling a weighted section out of a rational-map convolution. -/
theorem dist_smul_conv_add_le (e : ℕ) {f g : (ZMod p)[X]} (hMaximizingPair : IsOptimalProjectivePolynomialPair (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • projectiveConv p (C.map (primePointEmbedding p)) (fun v => w v • S.projectiveOrbitFiltration v ⊞₂ y v) (primePointEmbedding p s))
      (((projectiveDiagonalNodeScore (wt p ω e) C f g).toNat : ℝ≥0) • S.projectiveOrbitFiltration (primePointEmbedding p (evalProjectivePolynomialPair f g s)) ⊞₂
        (p : ℝ≥0) ^ e • projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s)) ≤
      C.card * (2 * radialNorm S.toIntegerProjectionGrading.gradingFiltration + 2 * (1 + √M.totalValuation)) := by
  let q : ℝ≥0 := (p : ℝ≥0) ^ e
  let E := primePointEmbedding (K := K) p
  let N := C.map E
  let t := E s
  let F := S.projectiveOrbitFiltration
  let B := 1 + √M.totalValuation
  let A := radialNorm S.toIntegerProjectionGrading.gradingFiltration
  let b := fun v => q • y v
  have scale (x : OnePoint K → DigitFiltration M) :
      q • projectiveConv p N x t = projectiveConv p N (fun v => q • x v) t := by
    rw [← projective_conv_prime_nodes_smul p x _ C e, (down_prime_point_embedding (K := K) p e s).1]
  obtain ⟨R, hR⟩ := (C.eventually_all.2 fun v _ => eventually_dist_round_le (b (E v))).exists
  let z0 := fun v => truncateToIntegralFiltration R (b v)
  let z1 := Function.extend E (fun v => (wt p ω e v : ℝ≥0) • F (E v) ⊞₂ z0 (E v)) 0
  have hz v := E.injective.extend_apply (fun v => (wt p ω e v : ℝ≥0) • F (E v) ⊞₂ z0 (E v)) 0 v
  have first : dist (projectiveConv p N (fun v => q • (w v • F v ⊞₂ y v)) t)
        (projectiveConv p N z1 t) ≤ N.card * (2 * A + B) := by
    apply dist_conv_le_card_mul
    refine forall_mem_map.2 fun v hv => ?_
    rw [show z1 (E v) = _ from hz v, smul_box_distrib, ← mul_smul, hw v hv]
    refine (dist_box_le_sum_dist _ _ _ _).trans (add_le_add ?_ ((dist_comm _ _).trans_le ((hR v hv).trans_eq (add_comm _ _))))
    rw [dist_smul_same_eq_abs_sub_mul]
    change _ * radialNorm (S.projectiveOrbitFiltration (E v)) ≤ 2 * A
    rw [norm_section_eq_base]
    exact mul_le_mul_of_nonneg_right (abs_pow_mul_sub_wt_le_two p ω e v) dist_nonneg
  rw [scale, scale]
  exact (dist_triangle _ _ _).trans <| (add_le_add first (by
    rw [conv_even_smul_box_eq_of_integral p hS C (z := z0) (z' := z1) (n := fun v => ⌊q * ω v / 2⌋₊)
      hMaximizingPair (fun v _ => ⟨R, truncate_to_integral_is_bounded _ _⟩)
      (fun v hv a => step_round_smul_preserves_stable (hy v hv) (ConvolutionApproximation.prime_pow_nnreal_ne_zero p e) R a) (fun v _ => hz v) s]
    exact (dist_box_right_le _ _ _).trans (dist_conv_le_card_mul p N t (forall_mem_map.2 fun v hv => (hR v hv).trans_eq (add_comm _ _))) : _ ≤ N.card * B)).trans_eq (by grind)

/-- Proves the exact convolution-splitting identity for a bounded section system S. -/
theorem conv_smul_box_eq_of_bounded : projectiveConv p (C.map (primePointEmbedding p)) (fun v => w v • S.projectiveOrbitFiltration v ⊞₂ y v) (primePointEmbedding p s) =
    limitScore C ω • S.projectiveOrbitFiltration (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s) := by
  choose f g hMaximizingPair _ using fun e => exists_maximizer_nonneg_of_even (wt p ω e) (fun v => even_two_mul _) C
  have hq := ConvolutionApproximation.prime_pow_nnreal_ne_zero p
  let B := C.card * (2 * radialNorm S.toIntegerProjectionGrading.gradingFiltration + 2 * (1 + √M.totalValuation))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * B) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (ConvolutionApproximation.tendsto_prime_pow_atTop p)).mul_const B
  refine tendsto_nhds_unique ?_ (ConvolutionApproximation.tendsto_box (tendsto_rescaled_rational_weight_smul p _
    (fun l => norm_section_eq_base S (primePointEmbedding p l)) C ω hMaximizingPair s) tendsto_const_nhds)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)
  have h := mul_le_mul_of_nonneg_left (dist_smul_conv_add_le p hS C hy hw s e (hMaximizingPair e))
    (NNReal.coe_nonneg ((p : ℝ≥0) ^ e)⁻¹)
  rw [← dist_scale_cone_points, smul_box_distrib,
    inv_smul_smul₀ (hq e), inv_smul_smul₀ (hq e)] at h
  simpa only [dist_comm, smul_smul] using h

end

end ProjectiveInterpolation

section

open Matrix
variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- Proves the exact convolution-splitting identity for an arbitrary section system S by bounded approximation. -/
theorem SpecialLinearFiltrationAction.conv_smul_box_eq (S : SpecialLinearFiltrationAction M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → DigitFiltration M) (hy : ∀ v ∈ C, ∀ a, S.IsEndomorphismStable ((y (primePointEmbedding p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (primePointEmbedding p v) = ω v)
    (s : OnePoint (ZMod p)) :
    projectiveConv p (C.map (primePointEmbedding p)) (fun v => w v • S.projectiveOrbitFiltration v ⊞₂ y v) (primePointEmbedding p s) =
      limitScore C ω • S.projectiveOrbitFiltration (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s) := by
  set N : Finset (OnePoint K) := C.map (primePointEmbedding p)
  set D := limitScore C ω • S.projectiveOrbitFiltration (primePointEmbedding p (limitPointMap C ω s))
  set H := projectiveConv p N y (primePointEmbedding p s)
  choose O n partitionStabilizer short hDepthLeOutside hlt using fun k : ℕ => S.exists_measure_of_left_cont_tail (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd hQuotientSections st' using fun k => S.exists_bounded_quotient_action (partitionStabilizer k) (hDepthLeOutside k) (hlt k)
  have lim :=
    squeeze_zero (fun k => subspace_rank_nonneg _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : DigitSubspace M → Prop}, (∃ δ > 0, ∀ O, subspaceRank O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hη : 0 < ε / (N.card + 4) := by positivity
  obtain ⟨k, h1, h2, h3, h4, h5⟩ := (ev (dist_le_quotient_dist_add_of_small_rank (projectiveConv p N (fun v => w v • S.projectiveOrbitFiltration v ⊞₂ y v) (primePointEmbedding p s)) (D ⊞₂ H) hη) |>.and <|
      ev (exists_small_rank_quotient_conv p N (fun v => w v • S.projectiveOrbitFiltration v ⊞₂ y v) (primePointEmbedding p s) hη) |>.and <|
      ev (exists_small_rank_quotient_conv p N y (primePointEmbedding p s) hη) |>.and <| ev (dist_quotient_box_le_of_small_rank D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (dist_quotient_box_le_of_small_rank (w v • S.projectiveOrbitFiltration v) (y v) hη)).exists
  have exact := ProjectiveInterpolation.conv_smul_box_eq_of_bounded p (bdd k) C (y := fun v => restrictFiltrationToInterval ⊤ (O k) le_top (y v))
    (fun v hv a => st' k _ (hy v hv a)) hw s
  simp only [hQuotientSections, ← restrict_filtration_to_interval_smul] at exact
  have h6 := dist_conv_le_card_mul p N (primePointEmbedding p s) h5
  rw [exact] at h6
  rw [dist_comm] at h2 h4
  linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h2 h6)
    ((dist_triangle _ _ _).trans (add_le_add ((ProjectiveInterpolation.dist_box_right_le (restrictFiltrationToInterval ⊤ (O k) le_top D) _ _).trans h3) h4))), mul_div_cancel₀ ε (by positivity : (N.card : ℝ) + 4 ≠ 0)]

end

namespace AtomlessApproximation

section

variable {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

/-- A submodule invariant under all coordinatewise endomorphisms is the image of a scalar matrix with a left inverse. -/
theorem exists_split_matrix_of_invariant {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (generated_subspace_action W t) ⊤ := by
  classical
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (generated_subspace_action W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Finset.sum_apply] at h
    simp [generated_subspace_action_apply, ← h, sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only at h
      conv_lhs => rw [← h]
      simp [← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    aesop

variable {M : RankedSubspaceSystem.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
/-- The block matrix applying a fixed matrix independently to each first coordinate while reassociating its output indices. -/
def tensorBlockMatrix (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

theorem tensor_block_matrix_slice (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q => generated_subspace_action M.W (tensorBlockMatrix ι t) z ((i, q.1), q.2)) = generated_subspace_action M.W t fun j => z (i, j) := by
  funext q
  simp only [generated_subspace_action_apply, tensorBlockMatrix, Fintype.sum_prod_type]
  rw [sum_eq_single i (fun j _ h => by simp_all) (by simp)]
  simp

theorem sum_smul_columns_mem {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem eq_zero_of_left_inverse_action {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : generated_subspace_action W a x = 0) :
    x = 0 := by
  rw [← generated_subspace_action_one_apply (R := K) x, ← h, ← generated_action_apply_apply_eq_mul, hx, map_zero]

/-- Flattening a tensor with a replicated subspace gives the block matrix image of a coordinate product. -/
theorem flat_replicate_tensor_eq_map (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubspaceSystem.finitePower κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((replicateSubspaceInFinitePower κ A).subspaceTensorBox T) = (Sub.indexedSubspaceProduct fun _ : ρ => A).map (tensorBlockMatrix ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := (DivisorProducts.mem_subspaceTensorBox_iff (M := M.finitePower κ)).1 (mem_flat_iff.1 hy)
    choose z _ hz using fun i =>
      Sub.mem_subspace_map.1 (hT ▸ (mem_flat_iff.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.mem_indexed_subspace_product.2 fun j => ?_, funext fun p => ?_⟩
    · convert sum_smul_columns_mem (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => mem_replicated_subspace_iff.1 (hc q.1) q.2
      rw [← generated_subspace_action_one_apply (R := K) (z _), ← h, ← generated_action_apply_apply_eq_mul, hz]
      rfl
    · exact congrFun ((tensor_block_matrix_slice t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine mem_flat_iff.2 ((DivisorProducts.mem_subspaceTensorBox_iff (M := M.finitePower κ)).2 ⟨fun m => mem_replicated_subspace_iff.2 fun k => ?_, fun i => ?_⟩)
    · convert sum_smul_columns_mem (t (m, k)) fun j => Sub.mem_indexed_subspace_product.1 hz j using 1
      exact funext fun i => congrFun (tensor_block_matrix_slice t z i) (m, k)
    · exact mem_flat_iff.1 (by
        rw [hT]
        exact ⟨_, trivial, (tensor_block_matrix_slice t z i).symm⟩)

/-- An injective matrix action preserves the rank of the subspace it maps. -/
theorem rank_map_eq_of_action_injective (t : Matrix μ ι K) (h : ∀ x, generated_subspace_action M.W t x = 0 → x = 0) (A : M.Sub ι) :
    subspaceRank (M := M) (A.map t) = subspaceRank A := by
  refine rank_matrix_map_of_trivial_kernel (Sub.ext fun x => ?_) A
  aesop

def proj_plane_conv_norm_sq_le (M : RankedSubspaceSystem.{0} K) : RankedSubspaceSystem.{0} K := (M.finitePower (Fin 2)).rescaleRank (1 / 2) (by norm_num)

/-- The normalized doubled system assigns half the rank of the corresponding flattened subspace. -/
theorem rank_normalized_double (A : (M.toSubspaceSystem.finitePower (Fin 2)).Sub ι) : subspaceRank (M := proj_plane_conv_norm_sq_le M) A = subspaceRank (M := M) (flat A) / 2 :=
  (rank_rescaled_system (M.finitePower (Fin 2)) (1 / 2) _ A).trans (by rw [rank_finite_power_eq_flat]
                                                                       push_cast
                                                                       ring)

/-- The canonical replication homomorphism into the rank-normalized two-coordinate system. -/
def doubleReplicationHom (M : RankedSubspaceSystem.{0} K) : M.toSubspaceSystem.Hom (proj_plane_conv_norm_sq_le M).toSubspaceSystem := replicationHom M.toSubspaceSystem (Fin 2)

/-- The normalized two-coordinate replication preserves the rank of every original subspace. -/
theorem rank_double_replication (A : M.Sub ι) : subspaceRank (M := proj_plane_conv_norm_sq_le M) ((doubleReplicationHom M).app ι A) = subspaceRank A := by
  refine (rank_normalized_double (M := M) ((doubleReplicationHom M).app ι A)).trans ?_
  show subspaceRank (flat (replicateSubspaceInFinitePower (Fin 2) A)) / 2 = _
  simp [flat_replicate_subspace, subspace_rank_product_eq_sum]

/-- In a normalized system the replicated family is independent of any family invariant under all coordinatewise endomorphisms. -/
theorem indep_replication_of_invariant (hM : M.totalValuation = 1) {𝒰 : Set ((proj_plane_conv_norm_sq_le M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.IsEndomorphismStable (f.compLeft (Fin 2))) :
    Indep (Set.range ((doubleReplicationHom M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := exists_generated_preimage_of_gens (doubleReplicationHom M) (𝒱 := Set.univ) (𝒰 := Set.range ((doubleReplicationHom M).app Unit))
    (fun _ ⟨V, e⟩ => ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := exists_split_matrix_of_invariant (flat T).1 fun f x hx =>
    IsGeneratedSubspace.stable_of_generated_subspace (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := by aesop
  rw [rank_double_replication, rank_normalized_double (M := M) T, rank_normalized_double (M := M) (((doubleReplicationHom M).app ι' A).subspaceTensorBox T)]
  change subspaceRank (flat ((replicateSubspaceInFinitePower (Fin 2) A).subspaceTensorBox T)) / 2 = _
  rw [flat_replicate_tensor_eq_map hst A hT', rank_map_eq_of_action_injective _ (fun z hz => funext fun p => congrFun (eq_zero_of_left_inverse_action hst _
    ((tensor_block_matrix_slice t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), hT', rank_map_eq_of_action_injective t (eq_zero_of_left_inverse_action hst) ⊤, rank_top_eq_card_mul_system_rank, hM]
  simp [subspace_rank_product_eq_sum] <;> ring

end

section

open Set ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- The probability measure assigning equal mass to a real number and its negative. -/
def symmetricPairLaw (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem symmetric_pair_law_apply (c : ℝ) (s : Set ℝ) : symmetricPairLaw c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [symmetricPairLaw, Measure.dirac_apply, ENNReal.div_eq_inv_mul, mul_add]

instance instIsProbabilityMeasureRealSymmetricPairLaw (c : ℝ) : IsProbabilityMeasure (symmetricPairLaw c) :=
  ⟨by simp only [symmetric_pair_law_apply, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem symmetric_pair_law_real_Ici (c a : ℝ) :
    (symmetricPairLaw c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, symmetric_pair_law_apply, indicator_apply]
  aesop

def sumThresholdSup (S : L) : ValuedFiltration L := (unitStep S).translateLevels (-(1 / 2))

theorem centered_indicator_step (S : L) (a : ℝ) : (sumThresholdSup S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [sumThresholdSup, step_translate_levels, step_unit_step]
  grind

theorem centered_indicator_support (S : L) : HasPrimeSupportInClosedInterval (sumThresholdSup S) (1 / 2) :=
  ⟨fun a ha => by grind [centered_indicator_step], fun a ha => by grind [centered_indicator_step]⟩

theorem pairing_centered_indicator (z : ValuedFiltration L) (S : L) : conePairing z (sumThresholdSup S) = conePairing z (unitStep S) - z.slopeMoment / 2 := by
  rw [sumThresholdSup, pairing_translate_right]
  ring

/-- Half-rank intersections with both subspaces imply balance of their centered indicator filtrations on the testing subspace. -/
theorem centered_indicators_balanced {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    IsSplitElement (sumThresholdSup S) (sumThresholdSup T) U := by
  show conePairing (unitStep U) (sumThresholdSup S) + conePairing (unitStep U) (sumThresholdSup T) = 0
  rw [pairing_centered_indicator, pairing_centered_indicator, pairing_unit_step_unit_step, pairing_unit_step_unit_step, slope_moment_unit_step, hS, hT]
  ring

variable (hm : totalValuation L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

/-- The pairing of centered half-rank indicators equals their intersection rank minus one quarter. -/
theorem pairing_centered_indicators (hT : val T = 1 / 2) : conePairing (sumThresholdSup S) (sumThresholdSup T) = val (S ⊓ T) - 1 / 4 := by
  rw [pairing_centered_indicator, sumThresholdSup, slope_moment_translate, slope_moment_unit_step, hS, hm, pairing_translate_left, pairing_unit_step_unit_step, slope_moment_unit_step, hT]
  ring

theorem norm_centered_indicator_half : radialNorm (sumThresholdSup S) = 1 / 2 := by
  have h := pairing_centered_indicators hm hS hS
  have h0 : 0 ≤ radialNorm (sumThresholdSup S) := dist_nonneg
  rw [cone_pairing_self, inf_idem, hS] at h
  nlinarith

/-- Disjoint half-rank subspaces in a unit-mass lattice determine opposite centered indicator filtrations. -/
theorem centered_indicators_opposite (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : IsOppositeFiltration (sumThresholdSup S) (sumThresholdSup T) := by
  refine box_eq_zero_of_eq_norm_pairing_le (by rw [norm_centered_indicator_half hm hT, norm_centered_indicator_half hm hS]) ?_
  rw [pairing_centered_indicators hm hS hT, h, NormalizedCompleteValuedLattice.val_bot, norm_centered_indicator_half hm hS]
  norm_num

theorem half_integer_mass_zero_and_step_eq : (sumThresholdSup S).slopeMeasure = symmetricPairLaw (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, slope_measure_real_Ici, symmetric_pair_law_real_Ici, centered_indicator_step]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | linarith | norm_num [htop, hS, NormalizedCompleteValuedLattice.val_bot]

omit hm hS

theorem law_smul_symmetric_pair {x : ValuedFiltration L} {r : ℝ} (hx : x.slopeMeasure = symmetricPairLaw r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).slopeMeasure = symmetricPairLaw (c * r) := by
  rw [law_smul_eq_map, hx, symmetricPairLaw, symmetricPairLaw, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp
  all_goals fun_prop

theorem HasPrimeSupportInClosedInterval.mapValuationPreserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight) (ht) {x : ValuedFiltration L} {R : ℝ} (hx : HasPrimeSupportInClosedInterval x R) :
    HasPrimeSupportInClosedInterval (mapValuationPreserving f statusFlagWeight ht x) R :=
  ⟨fun a ha => by rw [step_map_valuation_preserving, hx.low a ha, ht],
    fun a ha => by rw [step_map_valuation_preserving, hx.high a ha, map_bot_of_val_preserving f statusFlagWeight]⟩

theorem law_real_Ico_eq_step_rank_sub (x : ValuedFiltration L) {a b : ℝ} (h : a ≤ b) : x.slopeMeasure.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 h) measurableSet_Ici, slope_measure_real_Ici, slope_measure_real_Ici]

end

section

variable {M : RankedSubspaceSystem.{0} K}

/-- The intersection rank of members of independent subspace families equals the product of their ranks. -/
theorem rank_inf_eq_mul_of_indep {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    subspaceRank (S ⊓ T) = subspaceRank S * subspaceRank T := by
  have hi : M.Indep (fun ι _ => {X | IsGeneratedSubspace 𝒰 ι X})
      (fun ι _ => {X | IsGeneratedSubspace 𝒰' ι X}) := fun S hS T hT => h S T hS hT
  simpa only [Sub.subspace_pow_unit_eq] using hi.rank_inf_pow_eq_mul_of_indep
    (isClosedFamily_generatedSubspaces 𝒰) (isClosedFamily_generatedSubspaces 𝒰') (.gen hS) (.gen hT)

theorem indicator_integral_one (U : M.Sub Unit) : IsBoundedIntegralFiltration (unitStep U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [step_unit_step], by norm_num [step_unit_step]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [step_unit_step, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

/-- Evaluation at a node after its coordinate change is a fixed nonzero scalar multiple of the first coefficient. -/
theorem exists_scalar_eval_node_change (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    generated_subspace_action M.W (homogeneousEvaluationMatrix (toRealCoordinates v) 2) (generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [generated_subspace_action_apply, homogeneousEvaluationMatrix, homogeneousSubstitutionMatrix, rowLinearPolynomial, projectiveChartMatrix, toRealCoordinates, Fin.sum_univ_two, coeff_X,
        coeff_one]

/-- An evaluation bound places a linear section space inside the corresponding transformed node coefficient constraints. -/
theorem linear_section_le_node_condition {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (homogeneousEvaluationMatrix (toRealCoordinates v) 2) ≤ U) :
    X ≤ (PolynomialFiltrations.coordinateProduct fun j : Fin 2 => (unitStep U).step ((1 : ℕ) - j)).map (homogeneousSubstitutionMatrix (projectiveChartMatrix v) 2) := by
  obtain ⟨c, hc, hEventuallyLocal⟩ := exists_scalar_eval_node_change (M := M) v
  set H := homogeneousSubstitutionMatrix (projectiveChartMatrix v) 2
  have hs : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (homogeneous_substitution_det_ne_zero (by simp [projective_chart_det_eq_one]) _).isUnit
  calc X = (X.map H⁻¹).map H := by
        rw [Sub.subspace_map_map_eq_mul, hs, Sub.subspace_map_one]
    _ ≤ _ := Sub.subspace_map_mono _ (le_iInf fun j => ?_)
  refine Sub.subspace_map_le_iff_le_pullback.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : generated_subspace_action M.W H⁻¹ x 0 = c⁻¹ • generated_subspace_action M.W (homogeneousEvaluationMatrix (toRealCoordinates v) 2) x () := by
      have e := congrFun (hEventuallyLocal (generated_subspace_action M.W H⁻¹ x)) ()
      rw [generated_action_apply_apply_eq_mul H, hs, generated_subspace_action_one_apply] at e
      simp_all
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [step_unit_step]
    · funext u
      simpa [generated_subspace_action] using key
  · simp [step_unit_step]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

/-- A space of linear sections satisfying all node conditions evaluates into the convolution step at the node count minus one. -/
theorem eval_le_indicator_conv_step (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (homogeneousEvaluationMatrix (toRealCoordinates v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (homogeneousEvaluationMatrix (toRealCoordinates s) 2) ≤ (projectiveConv p N (fun v => unitStep (Λ v)) s).step (N.card - 1) := by
  let D := nodeDivisorData N (fun v => unitStep (Λ v)) 1
  have hidx : D.signedRelRank (N.card - 1) = 2 := by
    simp [DivisorFiltrationData.signedRelRank, DivisorFiltrationData.totalWindowRadius, D, nodeDivisorData]
  rw [projective_conv_eq_rounded p N _ s (fun v _ => indicator_integral_one (Λ v))]
  change _ ≤ (D.divisorFiltration.evaluationFiber (toRealCoordinates s)).step _
  rw [DivisorFiltrationData.generated_fiber_step_eq, hidx,
    DivisorFiltrationData.divisor_generated_eval_eq_diagonal D 2 (projective_coordinates_ne_zero s)]
  refine Sub.subspace_map_mono _ ((le_iInf fun i => ?_).trans (D.divisor_level_le_generated_of_le le_rfl))
  simp only [D, nodeDivisorData, (indicator_integral_one _).truncateToIntegralFiltration]
  exact linear_section_le_node_condition (h _ (N.equivFin.symm i).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

/-- The diagonal coefficient subspace in the doubled system whose evaluations yield the projective line family. -/
def universalLinearSection (M : RankedSubspaceSystem.{0} K) : (proj_plane_conv_norm_sq_le M).Sub (Fin 2) :=
  (flat (M := M.toSubspaceSystem)).symm (Sub.localFiltrationBoxDefect (fun q => if q.1 = q.2 then 1 else 0) ⊤)

/-- The subspace of the doubled system obtained by evaluating the universal linear section at a projective point. -/
def projectiveLineSubspace (M : RankedSubspaceSystem.{0} K) (s : OnePoint K) : (proj_plane_conv_norm_sq_le M).Sub Unit := (universalLinearSection M).map (homogeneousEvaluationMatrix (toRealCoordinates s) 2)

def coeffVectorOfScalarMultiples (s : OnePoint K) : Fin 2 → K := ![(toRealCoordinates s).2, (toRealCoordinates s).1]

private theorem flat_projective_line (s : OnePoint K) : flat (projectiveLineSubspace M s : (M.toSubspaceSystem.finitePower (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).localFiltrationBoxDefect fun q => coeffVectorOfScalarMultiples s q.2 := by
  refine (flat_map_replicated_matrix (M := M.toSubspaceSystem) (homogeneousEvaluationMatrix (toRealCoordinates s) 2) (universalLinearSection M)).trans ?_
  rw [universalLinearSection, flat.apply_symm_apply, Sub.subspace_vector_image_map]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, replicatedMatrix, homogeneousEvaluationMatrix, coeffVectorOfScalarMultiples, Fintype.sum_prod_type]

/-- A vector belongs to the projective line subspace exactly when its coordinates are the chosen line coordinates times a common vector. -/
theorem mem_projective_line_iff {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (projectiveLineSubspace M s).1 ↔ ∃ w : M.W, x = fun _ k => coeffVectorOfScalarMultiples s k • w := by
  show (fun p => x p.1 p.2) ∈ (flat (projectiveLineSubspace M s : (M.toSubspaceSystem.finitePower (Fin 2)).Sub Unit)).1 ↔ _
  rw [flat_projective_line, Sub.mem_subspace_vector_image]
  simp [funext_iff]

theorem line_coords_det_ne_zero {s s' : OnePoint K} (h : s ≠ s') : coeffVectorOfScalarMultiples s 0 * coeffVectorOfScalarMultiples s' 1 - coeffVectorOfScalarMultiples s 1 * coeffVectorOfScalarMultiples s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [coeffVectorOfScalarMultiples, toRealCoordinates,
      sub_eq_zero, eq_comm]

/-- Distinct projective line subspaces have trivial intersection. -/
theorem projective_lines_inf_eq_bot {s s' : OnePoint K} (h : s ≠ s') : projectiveLineSubspace M s ⊓ projectiveLineSubspace M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := mem_projective_line_iff.1 hx.1
  obtain ⟨w', hw'⟩ := mem_projective_line_iff.1 hx.2
  have hw : (coeffVectorOfScalarMultiples s 0 * coeffVectorOfScalarMultiples s' 1 - coeffVectorOfScalarMultiples s 1 * coeffVectorOfScalarMultiples s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (coeffVectorOfScalarMultiples s 0), smul_comm (coeffVectorOfScalarMultiples s 1), (congrFun (congrFun hw' ()) 0), (congrFun (congrFun hw' ()) 1),
      smul_comm (coeffVectorOfScalarMultiples s' 1), sub_self]
  rw [smul_eq_zero_iff_right (line_coords_det_ne_zero h)] at hw
  exact Sub.mem_subspace_bot_iff.2 (by simp [hw]
                                       rfl)

/-- Each projective line in the normalized doubled system has rank one half when the original system has unit mass. -/
theorem rank_projective_line_half (hM : M.totalValuation = 1) (s : OnePoint K) : subspaceRank (projectiveLineSubspace M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, coeffVectorOfScalarMultiples s k = 1 := by
    induction s using OnePoint.rec <;> simp [coeffVectorOfScalarMultiples, toRealCoordinates, Fin.exists_fin_two]
  rw [rank_normalized_double (projectiveLineSubspace M s), flat_projective_line, Sub.localFiltrationBoxDefect, rank_map_eq_of_action_injective, rank_top_eq_card_mul_system_rank, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [generated_subspace_action_apply, hk] using congrFun hx ((), k)

theorem normalized_double_mass_one (hM : M.totalValuation = 1) : (proj_plane_conv_norm_sq_le M).totalValuation = 1 :=
  (rank_normalized_double (ι := Unit) ⊤).trans (by rw [OrderIso.map_top, rank_top_eq_card_mul_system_rank, hM]; norm_num)

/-- Every projective line subspace is stable under coordinatewise application of an ambient endomorphism. -/
theorem projective_line_invariant (f : Module.End K M.W) (s : OnePoint K) : (projectiveLineSubspace M s).IsEndomorphismStable (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_projective_line_iff.1 hx
  exact mem_projective_line_iff.2 ⟨f w, funext fun _ => funext fun k => map_smul f (coeffVectorOfScalarMultiples s k) w⟩

end

section

variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem prime_point_zero : primePointEmbedding (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  simp [primePointEmbedding]
theorem prime_point_one : primePointEmbedding (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  simp [primePointEmbedding]
theorem prime_point_infty : primePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
/-- The standard projective triple consisting of zero, one and infinity, represented by points or their coordinate matrices. -/
abbrev standardTriple (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

theorem standard_triple_eq_map_prime : standardTriple K = (standardTriple (ZMod p)).map (primePointEmbedding p) := by
  classical
  simp [prime_point_zero, prime_point_one, prime_point_infty]

theorem standard_triple_card (K : Type) [Field K] : (standardTriple K).card = 3 := by
  simp

/-- Scaling a projective filtration family by an inverse prime power preserves its projective family properties. -/
theorem projective_family_inv_prime_pow {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L) (i : ℕ) :
    IsProjectiveFiltrationFamily p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp := ConvolutionApproximation.prime_pow_nnreal_ne_zero p i
  refine ⟨fun s s' h => (hL.opposite_pairs s s' h).smul _, fun s => ?_⟩
  have h := projective_conv_prime_nodes_smul p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (primePointEmbedding p s) (standardTriple (ZMod p)) i
  simp [smul_smul, (down_prime_point_embedding p i s).1, ← standard_triple_eq_map_prime] at h
  rw [← hL.conv_triple_eq_self s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- If the zero and infinity subspaces span the ambient space, the triple indicator convolution has full step at one. -/
theorem triple_indicator_conv_step_one_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (projectiveConv p (standardTriple K) (fun v => unitStep (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have hle := projective_conv_step_mono p (standardTriple K) (fun v => unitStep (Λ' v)) (fun v => unitStep (Λ v)) s
      (fun v _ a => by simp only [Λ', step_unit_step]; split_ifs <;> simp) 1
  rw [projective_conv_eq_of_zero_extension p _ s (N := {((0 : K) : OnePoint K), .infty}) (by simp)
    (fun v _ _ => by simp_all [Λ', unit_step_bot_eq_zero]), projective_conv_pair p _ s (by simp), ValuedFiltration.filtration_box_step] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h]
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1))) <;> norm_num [Λ', step_unit_step, hc.le]

variable (hM : M.totalValuation = 1)
include hM

/-- Convolving the three standard projective line indicators gives the indicator at the evaluation point shifted by one. -/
theorem triple_projective_line_conv (s : OnePoint K) :
    projectiveConv p (standardTriple K) (fun v => unitStep (projectiveLineSubspace M v)) s = (unitStep (projectiveLineSubspace M s)).translateLevels 1 := by
  refine (ValuedFiltration.eq_of_step_le_of_moment_le (fun a => ?_) (le_of_eq ?_)).symm
  · rw [step_translate_levels, step_unit_step]
    split_ifs with h1 h2
    · rw [← triple_indicator_conv_step_one_top p (NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val (le_of_eq (by
    have := ContinuousValuedLattice.val_sup_add_val_inf (projectiveLineSubspace M (0 : K)) (projectiveLineSubspace M .infty)
    rw [projective_lines_inf_eq_bot (by simp), NormalizedCompleteValuedLattice.val_bot, add_zero] at this
    rw [this]
    change (proj_plane_conv_norm_sq_le M).totalValuation = subspaceRank (projectiveLineSubspace M _) + subspaceRank (projectiveLineSubspace M _)
    rw [normalized_double_mass_one hM, rank_projective_line_half hM, rank_projective_line_half hM]
    norm_num))) s]
      exact (projectiveConv p _ _ s).anti (by linarith : a ≤ 1)
    · have := eval_le_indicator_conv_step p (standardTriple K) (projectiveLineSubspace M) (X := universalLinearSection M) (fun v _ => le_rfl) s
      rw [standard_triple_card] at this
      exact this.trans ((projectiveConv p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [degree_projective_conv, ValuedFiltration.slope_moment_translate, ValuedFiltration.slope_moment_unit_step, sum_congr rfl fun v _ => ValuedFiltration.slope_moment_unit_step _]
    change ∑ v ∈ standardTriple K, subspaceRank (projectiveLineSubspace M v) = subspaceRank (projectiveLineSubspace M s) + 1 * (proj_plane_conv_norm_sq_le M).totalValuation
    simp [rank_projective_line_half hM, normalized_double_mass_one hM]
    norm_num

def local_scalar_map_eq_valuation_shift (M : RankedSubspaceSystem.{0} K) (s : OnePoint K) : DigitFiltration (proj_plane_conv_norm_sq_le M) := sumThresholdSup (projectiveLineSubspace M s)

omit [IsAlgClosed K] in
theorem centered_projective_lines_opposite {s s' : OnePoint K} (h : s ≠ s') : IsOppositeFiltration (local_scalar_map_eq_valuation_shift M s) (local_scalar_map_eq_valuation_shift M s') :=
  centered_indicators_opposite (L := DigitSubspace (proj_plane_conv_norm_sq_le M)) (normalized_double_mass_one hM) (rank_projective_line_half hM s) (rank_projective_line_half hM s') (projective_lines_inf_eq_bot h)

/-- The centered projective line filtrations form a projective filtration family in the normalized doubled system. -/
theorem centered_lines_projective_family : IsProjectiveFiltrationFamily p (local_scalar_map_eq_valuation_shift M) := by
  refine ⟨fun s s' h => centered_projective_lines_opposite hM ((primePointEmbedding p).injective.ne h), fun s => ?_⟩
  change projectiveConv p (standardTriple K) (fun v => (unitStep (projectiveLineSubspace M v)).translateLevels (-(1 / 2))) _ = _
  rw [projective_conv_shift, triple_projective_line_conv p hM, ValuedFiltration.translate_levels_translate_levels, sum_const, standard_triple_card]
  simp [local_scalar_map_eq_valuation_shift, sumThresholdSup]
  norm_num

omit [IsAlgClosed K] in
/-- The replicated original subspaces are independent of all steps of the centered projective line family. -/
theorem indep_replication_projective_steps : Indep (Set.range ((doubleReplicationHom M).app Unit)) {U | ∃ s a, U = (local_scalar_map_eq_valuation_shift M s).step a} := by
  refine indep_replication_of_invariant hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [local_scalar_map_eq_valuation_shift, centered_indicator_step]
  split_ifs
  · simp [Sub.IsEndomorphismStable]
  · exact projective_line_invariant f s
  · exact fun x hx => by simp_all
                         exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
/-- The centered projective line filtrations are compatible with every filtration transported by the replication homomorphism. -/
theorem projective_lines_compatible_map (s s' : OnePoint K) (x : DigitFiltration M) :
    IsSplitAlongFiltration (local_scalar_map_eq_valuation_shift M s) (local_scalar_map_eq_valuation_shift M s') (mapFiltration (doubleReplicationHom M) rank_double_replication x) := fun a => by
  have h t : val ((doubleReplicationHom M).app Unit (x.step a) ⊓ projectiveLineSubspace M t) =
      val ((doubleReplicationHom M).app Unit (x.step a)) / 2 := by
    have := rank_inf_eq_mul_of_indep (S := (doubleReplicationHom M).app Unit (x.step a)) (T := projectiveLineSubspace M t) (indep_replication_projective_steps hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [local_scalar_map_eq_valuation_shift, centered_indicator_step]
                             norm_num⟩
    rw [rank_projective_line_half hM] at this
    simpa
  exact centered_indicators_balanced (h s) (h s')

end

section

open Set
open scoped Measure
/-- Every half-open interval of the given length has measure at most the specified bound. -/
def HasIntervalMassBound (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem HasIntervalMassBound.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : HasIntervalMassBound ν g m) (le : g' ≤ g) : HasIntervalMassBound ν g' m :=
  fun a => (measure_mono (Set.Ico_subset_Ico_right (by linarith))).trans (h a)

/-- The convolution mass of a half-open interval is the integral of its translated interval masses. -/
theorem convolution_Ico_eq_lintegral (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  grind

/-- Convolving on the left by a probability measure preserves a uniform interval mass bound. -/
theorem HasIntervalMassBound.convolution_left_probability {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : HasIntervalMassBound ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : HasIntervalMassBound (μ ∗ ν) g m := fun a => by
  rw [convolution_Ico_eq_lintegral]
  exact (lintegral_mono fun x => h _).trans (by simp)

/-- Convolution with a symmetric two-point law halves the interval mass bound when the tested interval length is halved. -/
theorem HasIntervalMassBound.convolve_symmetric_half {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : HasIntervalMassBound ν (2 * c) m) :
    HasIntervalMassBound (ν ∗ symmetricPairLaw (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, convolution_Ico_eq_lintegral, symmetricPairLaw, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac, show a - -(c * (1 / 2)) = a - c * (1 / 2) + c by ring]
  have hb := h (a - c * (1 / 2))
  rw [two_mul, ← add_assoc, ← Ico_union_Ico_eq_Ico (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc),
    measure_union Ico_disjoint_Ico_same measurableSet_Ico] at hb
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hb 2)
  simp [smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- The law obtained by iteratively convolving the point mass at zero with symmetric two-point measures at the prescribed half-scales. -/
def signSumLaw (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => signSumLaw c n ∗ symmetricPairLaw (c n * (1 / 2))

instance sign_sum_law_probability (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (signSumLaw c n)
  | 0 => by rw [signSumLaw]
            infer_instance
  | n + 1 => by have := sign_sum_law_probability c n
                rw [signSumLaw]
                infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (hTwiceNextLe : ∀ n, 2 * c (n + 1) ≤ c n)
include pos hTwiceNextLe

/-- Separated nonnegative scales give a dyadically decreasing interval mass bound for the finite sign sum law. -/
theorem sign_sum_interval_bound (n : ℕ) : HasIntervalMassBound (signSumLaw c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simp [prob_le_one]
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.convolve_symmetric_half (pos n)).mono (hTwiceNextLe n)

/-- The interval mass bound attained at one stage of a separated sign sum persists at all later stages. -/
theorem sign_sum_interval_bound_of_le {n m : ℕ} (h : n ≤ m) : HasIntervalMassBound (signSumLaw c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact sign_sum_interval_bound pos hTwiceNextLe n
  | succ m _ ih =>
    rw [signSumLaw, Measure.conv_comm]
    exact ih.convolution_left_probability _

end

section

open scoped Measure
variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

/-- The family obtained by replicating the original filtrations and adding a scaled centered projective line at each point. -/
def appendDigitFamily (L : OnePoint K → DigitFiltration M) (c : ℝ≥0) (s : OnePoint K) : DigitFiltration (proj_plane_conv_norm_sq_le M) :=
  mapFiltration (doubleReplicationHom M) rank_double_replication (L s) ⊞₂ c • local_scalar_map_eq_valuation_shift M s

section One
variable (hM : M.totalValuation = 1) {L : OnePoint K → DigitFiltration M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

/-- Scaled projective line filtrations at distinct points satisfy the required compatibility with replicated filtrations. -/
theorem scaled_lines_replication_compatible (h : s ≠ s') (c : ℝ≥0) (x : DigitFiltration M) :
    FlatLocus (c • local_scalar_map_eq_valuation_shift M s) (c • local_scalar_map_eq_valuation_shift M s') (mapFiltration (doubleReplicationHom M) rank_double_replication x) :=
  ((centered_projective_lines_opposite hM h).is_split_along_iff_flat_locus.1 (projective_lines_compatible_map hM s s' x)).flat_locus_smul_directions c

/-- Adding the same scaled projective digit family preserves opposition at distinct points. -/
theorem opposite_append_projective_digit (h : s ≠ s') (o : IsOppositeFiltration (L s) (L s')) : IsOppositeFiltration (appendDigitFamily L c s) (appendDigitFamily L c s') :=
  (box_opposite_pairs_in_common_flat ((centered_projective_lines_opposite hM h).smul c)
    (RankedSubspaceSystem.opposite_map_filtration (doubleReplicationHom M) rank_double_replication o)
    (scaled_lines_replication_compatible hM h c _) (scaled_lines_replication_compatible hM h c _)).1

/-- Compatibility with an opposite pair persists after adjoining scaled projective digits and replicating the testing filtration. -/
theorem compatible_append_projective_digit (h : s ≠ s') (o : IsOppositeFiltration (L s) (L s')) {y : DigitFiltration M} (k : IsSplitAlongFiltration (L s) (L s') y) :
    IsSplitAlongFiltration (appendDigitFamily L c s) (appendDigitFamily L c s') (mapFiltration (doubleReplicationHom M) rank_double_replication y) := by
  refine (opposite_append_projective_digit hM h o).is_split_along_iff_flat_locus.2 ((box_opposite_pairs_in_common_flat ((centered_projective_lines_opposite hM h).smul c)
    (RankedSubspaceSystem.opposite_map_filtration (doubleReplicationHom M) rank_double_replication o)
    (scaled_lines_replication_compatible hM h c _) (scaled_lines_replication_compatible hM h c _)).2 _ (scaled_lines_replication_compatible hM h c _) ?_)
  simpa [FlatLocus, map_filtration_pairing] using o.is_split_along_iff_flat_locus.1 k

/-- Adding a nonzero scaled projective digit convolves the original filtration law with the corresponding symmetric two-point law. -/
theorem law_append_projective_digit (hc : c ≠ 0) (s : OnePoint K) : (appendDigitFamily L c s).slopeMeasure = (L s).slopeMeasure ∗ symmetricPairLaw (c * (1 / 2)) := by
  have e : (local_scalar_map_eq_valuation_shift M s).slopeMeasure = symmetricPairLaw (1 / 2) := half_integer_mass_zero_and_step_eq (L := (proj_plane_conv_norm_sq_le M).Sub Unit) (normalized_double_mass_one hM) (rank_projective_line_half hM s)
  rw [appendDigitFamily, ValuedFiltration.slope_measure_box_eq_map_add, ValuedFiltration.jointMeasure_eq_prod_of_indep, map_filtration_slope_measure, law_smul_symmetric_pair e hc]
  · rfl
  · intro a b
    exact rank_inf_eq_mul_of_indep (indep_replication_projective_steps hM) ⟨_, rfl⟩ ⟨s, b / c, smul_filtration_step hc _ _⟩

/-- The distance from a replicated filtration to its extension by a projective digit equals half the digit scale. -/
theorem dist_append_projective_digit (s : OnePoint K) : dist (mapFiltration (doubleReplicationHom M) rank_double_replication (L s)) (appendDigitFamily L c s) = c * (1 / 2) := by
  rw [appendDigitFamily, dist_left_box_eq_radial_norm, radial_norm_smul, local_scalar_map_eq_valuation_shift, norm_centered_indicator_half (L := (proj_plane_conv_norm_sq_le M).Sub Unit) (normalized_double_mass_one hM) (rank_projective_line_half hM s)]
end One

/-- Any transformation preserving compatibility at distinct prime-field points preserves compatibility with the standard triple. -/
theorem triple_compatible_of_pairwise {M' : RankedSubspaceSystem.{0} K} {L : OnePoint K → DigitFiltration M} {L' : OnePoint K → DigitFiltration M'} {y : DigitFiltration M} {y' : DigitFiltration M'}
    (h : ∀ s s', s ≠ s' → IsSplitAlongFiltration (L (primePointEmbedding p s)) (L (primePointEmbedding p s')) y → IsSplitAlongFiltration (L' (primePointEmbedding p s)) (L' (primePointEmbedding p s')) y')
    (k : IsTripleCompatible L y) : IsTripleCompatible L' y' := by
  rw [IsTripleCompatible, ← prime_point_zero p, ← prime_point_one p, ← prime_point_infty p] at *
  simp_all

/-- Appending a projective digit scaled by an inverse prime power preserves the projective filtration family properties. -/
theorem projective_family_append_digit (hM : M.totalValuation = 1) {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L) (i : ℕ) :
    IsProjectiveFiltrationFamily p (appendDigitFamily L ((p : ℝ≥0) ^ i)⁻¹) := by
  refine ⟨fun s s' h => opposite_append_projective_digit hM ((primePointEmbedding p).injective.ne h) (hL.opposite_pairs s s' h), fun s => ?_⟩
  have e := projective_conv_box_of_indep p (standardTriple K) (fun v => mapFiltration (doubleReplicationHom M) rank_double_replication (L v))
    (fun v => ((p : ℝ≥0) ^ i)⁻¹ • local_scalar_map_eq_valuation_shift M v) (primePointEmbedding p s) (indep_replication_projective_steps hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, smul_filtration_step (inv_ne_zero (ConvolutionApproximation.prime_pow_nnreal_ne_zero p i)) _ _⟩
  rwa [projective_conv_map_hom, hL.conv_triple_eq_self, (projective_family_inv_prime_pow p (centered_lines_projective_family p hM) i).conv_triple_eq_self] at e

theorem preserves_unit_rank_comp {N P : RankedSubspaceSystem.{0} K} {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem} (hφ : ∀ A, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A)
    {ψ : N.toSubspaceSystem.Hom P.toSubspaceSystem} (hψ : ∀ A, subspaceRank (M := P) (ψ.app Unit A) = subspaceRank A) (A : M.Sub Unit) :
    subspaceRank (M := P) ((ψ.comp φ).app Unit A) = subspaceRank A := by simp_all

theorem map_filtration_comp {N P : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (hφ) (ψ : N.toSubspaceSystem.Hom P.toSubspaceSystem) (hψ) (x : DigitFiltration M) :
    mapFiltration (ψ.comp φ) (preserves_unit_rank_comp hφ hψ) x = mapFiltration ψ hψ (mapFiltration φ hφ x) := rfl

structure EquivariantRankArrow (L : OnePoint K → DigitFiltration M) (r : ℝ) (ν : Measure ℝ) where
  N : RankedSubspaceSystem.{0} K
  mass : N.totalValuation = 1
  φ : M.toSubspaceSystem.Hom N.toSubspaceSystem
  preserves_unit_rank : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A
  T : OnePoint K → DigitFiltration N
  is_projective_family : IsProjectiveFiltrationFamily p T
  pairwise_split : ∀ s s' y, s ≠ s' → IsSplitAlongFiltration (L (primePointEmbedding p s)) (L (primePointEmbedding p s')) y →
    IsSplitAlongFiltration (T (primePointEmbedding p s)) (T (primePointEmbedding p s')) (mapFiltration φ preserves_unit_rank y)
  dist_le : ∀ s, dist (T s) (mapFiltration φ preserves_unit_rank (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, ValuedFiltration.HasPrimeSupportInClosedInterval y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncateRange A)
  law : ∀ s, (T s).slopeMeasure = (L s).slopeMeasure ∗ ν

variable {p} {L : OnePoint K → DigitFiltration M} {r r' : ℝ} {ν : Measure ℝ}

/-- Extend an approximation by one scaled projective digit while updating its error radius and convolving its noise law. -/
def EquivariantRankArrow.appendProjectiveDigit [SFinite ν] (S : EquivariantRankArrow p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    EquivariantRankArrow p L r' (ν ∗ symmetricPairLaw ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) :=
  ⟨proj_plane_conv_norm_sq_le S.N, normalized_double_mass_one S.mass, (doubleReplicationHom S.N).comp S.φ, preserves_unit_rank_comp S.preserves_unit_rank rank_double_replication,
  appendDigitFamily S.T ((p : ℝ≥0) ^ i)⁻¹, projective_family_append_digit p S.mass S.is_projective_family i, fun s s' y ne k => by
    rw [map_filtration_comp S.φ S.preserves_unit_rank (doubleReplicationHom S.N) rank_double_replication]
    exact compatible_append_projective_digit S.mass ((primePointEmbedding p).injective.ne ne) (S.is_projective_family.opposite_pairs s s' ne) (S.pairwise_split s s' y ne k),
  fun s => by
    rw [map_filtration_comp S.φ S.preserves_unit_rank (doubleReplicationHom S.N) rank_double_replication]
    refine (dist_triangle _ (mapFiltration (doubleReplicationHom S.N) rank_double_replication (S.T s)) _).trans ?_
    rw [dist_comm, dist_append_projective_digit S.mass, (isometry_map_filtration _ _).dist_eq]
    linarith [S.dist_le s],
  fun s A => by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := exists_ne s
    refine ⟨mapFiltration (doubleReplicationHom S.N) rank_double_replication y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • local_scalar_map_eq_valuation_shift S.N s,
      (PolynomialFiltrations.IntegralStepCalculus.bounded_support_box_add (HasPrimeSupportInClosedInterval.mapValuationPreserving _ _ _ hy) ((centered_indicator_support _).smul _)).mono (by linarith), ?_⟩
    rw [appendDigitFamily, FlatLocus.dist_box_le_sum_dist ((centered_projective_lines_opposite S.mass hs.symm).smul _) (scaled_lines_replication_compatible S.mass hs.symm _ _) (scaled_lines_replication_compatible S.mass hs.symm _ _),
      (isometry_map_filtration _ _).dist_eq]
    simp_all,
  fun s => by rw [law_append_projective_digit S.mass (inv_ne_zero (ConvolutionApproximation.prime_pow_nnreal_ne_zero p i)), S.law, Measure.conv_assoc]⟩

variable (p) in
/-- The inverse prime power at the sum of the starting level and digit index. -/
def digitScale (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem digit_scale_pos (i₀ n : ℕ) : 0 < digitScale p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem twice_next_digit_scale_le (i₀ n : ℕ) : 2 * digitScale p i₀ (n + 1) ≤ digitScale p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  simp only [digitScale, NNReal.coe_inv, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  bound

/-- A finite sequence of separated projective digits gives an extension with the specified distance bound and sign sum law. -/
theorem nonempty_finite_digit_extension (hM : M.totalValuation = 1) (hL : IsProjectiveFiltrationFamily p L) (i₀ n : ℕ) :
    Nonempty (EquivariantRankArrow p L (digitScale p i₀ 0 - digitScale p i₀ n) (signSumLaw (digitScale p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨⟨M, hM, Hom.identityHom _, fun _ => rfl, L, hL, fun _ _ _ _ k => k, fun s => (dist_self (L s)).le,
      fun s A => ⟨_, (bounded_support_truncate_range _ _).mono (add_zero _).ge, le_rfl⟩, fun _ => (Measure.conv_dirac_zero _).symm⟩⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := twice_next_digit_scale_le (p := p) i₀ n
    exact ⟨S.appendProjectiveDigit (i₀ + n) (by simp [digitScale] at h ⊢
                                                linarith)⟩

end

section

open scoped Measure
section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L i)] {N : Type u} [NormalizedCompleteValuedLattice N]
  (U : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 L N) {x y z : ∀ i, ValuedFiltration (L i)} (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x)
include hx

theorem opposite_ultraproduct_filtrations (hy : ValuedFiltration.IsUltrafilterTight 𝒰 y) (h : ∀ i, IsOppositeFiltration (x i) (y i)) : IsOppositeFiltration (U.filtrationUltralimit x) (U.filtrationUltralimit y) :=
  (U.filtration_ultralimit_box hx hy).2.symm.trans ((U.filtration_ultralimit_congr (.of_forall h)).trans (U.filtration_ultralimit_const 0).2)

/-- Filtration ultralimits preserve compatibility with opposite pairs under the required uniform tail bounds. -/
theorem compatible_filtration_ultralimit (hy : ValuedFiltration.IsUltrafilterTight 𝒰 y) (hz : ValuedFiltration.IsUltrafilterTight 𝒰 z) (o : ∀ i, IsOppositeFiltration (x i) (y i))
    (h : ∀ i, IsSplitAlongFiltration (x i) (y i) (z i)) : IsSplitAlongFiltration (U.filtrationUltralimit x) (U.filtrationUltralimit y) (U.filtrationUltralimit z) :=
  ((opposite_ultraproduct_filtrations U hx hy o).is_split_along_iff_pairing_sum_zero _).2 <| tendsto_nhds_unique ((U.ultralimit_extensionality hz hx).add (U.ultralimit_extensionality hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).is_split_along_iff_pairing_sum_zero _).1 (h i)).symm)

/-- An eventual uniform bound on positive-length interval masses bounds every atom of the limiting filtration law. -/
theorem ultralimit_atom_le_of_interval_bound {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), HasIntervalMassBound (x i).slopeMeasure g m)
    (a : ℝ) : (U.filtrationUltralimit x).slopeMeasure {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.filtrationUltralimit x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.filtration_ultralimit_step_eq hx a).le.trans (iInf₂_le _ (by simp_all))
  calc (U.filtrationUltralimit x).slopeMeasure {a} ≤ (U.filtrationUltralimit x).slopeMeasure (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]
                exact ENNReal.ofReal_le_ofReal (by
    rw [law_real_Ico_eq_step_rank_sub _ (by linarith [hc])]
    refine (sub_le_sub (ContinuousValuedLattice.val_le_val_of_le top) (ContinuousValuedLattice.val_le_val_of_le ((U.filtration_ultralimit_step_eq hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)))).trans (le_of_tendsto
      ((U.tendsto_val_of_tendsto _).sub (U.tendsto_val_of_tendsto fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← law_real_Ico_eq_step_rank_sub _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]
                                                                                        ring]
    exact ENNReal.toReal_mono hm (hi _))
end Ultra

variable {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → DigitFiltration M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, EquivariantRankArrow p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

include S in
theorem exists_from_compatible_truncations (stepRankOscillation : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), HasIntervalMassBound (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.totalValuation = 1) : ∃ (M' : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
      (hφ : ∀ A : M.Sub Unit, subspaceRank (M := M') (φ.app Unit A) = subspaceRank A) (L' : OnePoint K → DigitFiltration M'),
      IsProjectiveFiltrationFamily p L' ∧ HasAtomlessPrimeLaws p L' ∧ (∀ s, dist (L' s) (mapFiltration φ hφ (L s)) ≤ ρ) ∧
      ∀ y, IsTripleCompatible L y → IsTripleCompatible L' (mapFiltration φ hφ y) := by
  have ht (s : OnePoint K) : ValuedFiltration.IsUltrafilterTight 𝒰 fun i => (S i).T s := by
    refine ValuedFiltration.IsUltrafilterTight.of_approximation_by_tight_families fun ε hε => ?_
    obtain ⟨A, hA⟩ := ValuedFiltration.IsUltrafilterTight.tight_of_eventually_fixed_slope_measure (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
    choose y hy hd using fun i => (S i).tail s A
    refine ⟨y, .of_truncation_eq_self (A + ρ) (.of_forall fun i => ValuedFiltration.HasPrimeSupportInClosedInterval.truncate_range_eq_self_of_bounded ((hy i).mono ?_)),
      hA.mono fun i e => (hd i).trans e⟩
    simp_all
  obtain ⟨N, ⟨U⟩⟩ := ultralimit_order_map_compat 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) ((U.homToUltraproduct fun i => (S i).φ).app Unit A) = subspaceRank A := fun A => by
    simp [U.hom_to_ultraproduct_app, U.ultraproduct_class_rank, (S _).preserves_unit_rank, real_ultralimit_const]
  have hActionCompatibility (y : DigitFiltration M) : mapFiltration _ hφ y = U.filtrationUltralimit fun i => mapFiltration (S i).φ (S i).preserves_unit_rank y :=
    (U.subspaceLatticeUltraproduct Unit).map_fixed_filtration_ultralimit _ _ _ _ _ _ (fun _ => rfl) y
  have family_is_ultrafilter_tight (y : DigitFiltration M) : ValuedFiltration.IsUltrafilterTight 𝒰 fun i => mapFiltration (S i).φ (S i).preserves_unit_rank y :=
    .tight_of_eventually_fixed_slope_measure (.of_forall fun i => map_filtration_slope_measure _ _ y)
  have : ∀ s, IsProbabilityMeasure (L s).slopeMeasure := fun s =>
    isProbabilityMeasure_iff_real.2 ((ValuedFiltration.slope_measure_real_univ _).trans hM)
  refine ⟨N, _, hφ, fun s => U.filtrationUltralimit fun i => (S i).T s, ⟨fun s s' ne => opposite_ultraproduct_filtrations (U.subspaceLatticeUltraproduct Unit) (ht _) (ht _) fun i => (S i).is_projective_family.opposite_pairs s s' ne, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (projective_conv_ultralimit p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => ht v).trans
      (congrArg U.filtrationUltralimit (funext fun i => (S i).is_projective_family.conv_triple_eq_self s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := stepRankOscillation n
    exact ultralimit_atom_le_of_interval_bound (U.subspaceLatticeUltraproduct Unit) (ht _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]
                            exact e.convolution_left_probability _) a
  · rw [hActionCompatibility]
    exact le_of_tendsto ((U.subspaceLatticeUltraproduct Unit).ultralimit_map_compatibility (ht s) (family_is_ultrafilter_tight _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [hActionCompatibility]
    exact triple_compatible_of_pairwise p fun s s' ne k => compatible_filtration_ultralimit _ (ht _) (ht _) (family_is_ultrafilter_tight y)
      (fun i => (S i).is_projective_family.opposite_pairs s s' ne) fun i => (S i).pairwise_split s s' y ne k

end

end AtomlessApproximation

section

open Matrix AtomlessApproximation
variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- A projective filtration family on a unit-mass system has arbitrarily close atomless approximations in rank-preserving extensions. -/
theorem IsProjectiveFiltrationFamily.exists_atomless_approximation (hM : M.totalValuation = 1) {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M') (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (L' : OnePoint K → DigitFiltration M'),
      IsProjectiveFiltrationFamily p L' ∧ HasAtomlessPrimeLaws p L' ∧ (∀ s, dist (L' (primePointEmbedding p s)) (RankedSubspaceSystem.mapFiltration φ hφ (L (primePointEmbedding p s))) ≤ ε) ∧
      ∀ y, IsTripleCompatible L y → IsTripleCompatible L' (RankedSubspaceSystem.mapFiltration φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  have w := digit_scale_pos (p := p) i₀
  have h0 : digitScale p i₀ 0 < ε := by aesop
  obtain ⟨M', φ, hφ, L', h⟩ := exists_from_compatible_truncations (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (nonempty_finite_digit_extension hM hL i₀ n).some) (fun n => show _ ≤ ε by grind)
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        sign_sum_interval_bound_of_le (w · |>.le) (twice_next_digit_scale_le i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩

end

namespace BinomialFiltrationBounds

section

open SubspaceSystem.Sub (unitSubmodule mem_iff_apply_unit_mem unit_submodule_mono)
variable {M : RankedSubspaceSystem.{0} K}

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
/-- The upper triangular matrix whose entries are binomial coefficients of the column and row indices. -/
def binomialCoeffMatrix (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
/-- The matrix taking a coefficient vector to its strict suffix sums. -/
def tailSumMatrix (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem eval_one_action_eq_sum {e : ℕ} (f : Fin e → M.W) : generated_subspace_action M.W (ev K e) f () = ∑ i, f i := by
  simp [generated_subspace_action_apply, ev]

theorem tail_sum_matrix_apply {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    generated_subspace_action M.W (tailSumMatrix K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp [generated_subspace_action_apply, tailSumMatrix]

private theorem sum_choose_lt_eq_choose_succ {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← sum_filter,
    show (range e).filter (· < k) = range k from ext fun i => by grind]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

/-- The binomial coefficient functional of a tail sum is the next binomial coefficient functional of the original vector. -/
theorem binomial_coeff_tail_sum {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (generated_subspace_action M.W (tailSumMatrix K e) f) = co (j + 1) f := by
  simp [co, tail_sum_matrix_apply, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_choose_lt_eq_choose_succ (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, sum_smul]
  simp

theorem eq_zero_of_sum_and_tail_sum_zero {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : generated_subspace_action M.W (tailSumMatrix K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simp_all
    · by_cases hm : m < e
      · simpa [tail_sum_matrix_apply] using congrFun h ⟨m, hm⟩
      · exact sum_eq_zero fun k _ => by grind
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single i] at this
  · simp_all
  · grind
  simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def SectionConstraints (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  PolynomialFiltrations.coordinateProduct (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (PolynomialFiltrations.coordinateProduct fun j : Fin e => P (l - j)).pullbackTensorValuation (binomialCoeffMatrix K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (SectionConstraints A A' P e l).map (ev K e)

variable {A A' P}
/-- Section membership is characterized by the two coefficient bounds and the filtration bounds on all binomial coefficient sums. -/
theorem mem_constrained_sections_iff {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (SectionConstraints A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ unitSubmodule (A i) ∧ f i ∈ unitSubmodule (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ unitSubmodule (P (l - j)) := by
  change f ∈ (PolynomialFiltrations.coordinateProduct _).1 ∧ generated_subspace_action M.W (binomialCoeffMatrix K e) f ∈ (PolynomialFiltrations.coordinateProduct _).1 ↔ _
  rw [mem_coordinate_product_iff, mem_coordinate_product_iff]
  refine and_congr Iff.rfl ⟨fun h j => if hj : j < e then h ⟨j, hj⟩ else ?_, fun h j => h j⟩
  rw [show co j f = 0 from sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le (not_lt.1 hj)), Nat.cast_zero, zero_smul]]
  simp


theorem section_value_le_step (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_iff_apply_unit_mem, eval_one_action_eq_sum]
  simpa [co] using (mem_constrained_sections_iff.1 hf).2 0

/-- The constrained section space is trivial when every allowed coefficient intersection is trivial. -/
theorem sections_eq_bot_of_inf_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : SectionConstraints A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_constrained_sections_iff.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

/-- The section rank is bounded by its evaluation rank plus the preceding section rank at the lowered filtration level. -/
theorem section_rank_le_value_add_prev (e : ℕ) (l : ℤ) :
    subspaceRank (SectionConstraints A A' P (e + 1) l) ≤ subspaceRank (Val A A' P (e + 1) l) + subspaceRank (SectionConstraints A A' P e (l - 1)) := by
  set S := SectionConstraints A A' P (e + 1) l
  set Z := S ⊓ Sub.pullbackTensorValuation (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (eval_one_action_eq_sum f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have integerNodeProjectiveConv : Z ⊓ Sub.pullbackTensorValuation (tailSumMatrix K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (eq_zero_of_sum_and_tail_sum_zero (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [rank_eq_matrix_image_add_kernel (ev K (e + 1)) S, rank_eq_matrix_image_add_kernel (tailSumMatrix K e) Z, integerNodeProjectiveConv, subspace_rank_bot, add_zero]
  refine add_le_add le_rfl (subspace_rank_mono ?_)
  rintro _ ⟨f, hf, rfl⟩
  have h₀ := h0 f hf
  have hf' := mem_constrained_sections_iff.1 hf.1
  refine mem_constrained_sections_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : generated_subspace_action M.W (tailSumMatrix K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [tail_sum_matrix_apply, eq_neg_iff_add_eq_zero, ← sum_add_distrib]
      grind
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact unit_submodule_mono (hA hk) (hf'.1 k).1
    simp
  · rw [tail_sum_matrix_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact unit_submodule_mono (hA' (by omega)) (hf'.1 k).2
    simp
  · rw [binomial_coeff_tail_sum, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by omega]
    aesop

/-- Iterating the rank recurrence from a trivial section space bounds the section rank by a sum of evaluation ranks. -/
theorem section_rank_le_sum_value_ranks {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    subspaceRank (SectionConstraints A A' P (e + t) l) ≤ ∑ s ∈ range t, subspaceRank (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [sum_range_zero, add_zero, sections_eq_bot_of_inf_eq_bot h, subspace_rank_bot]
  | succ t ih =>
    have key := section_rank_le_value_add_prev hA hA' (P := P) (e + t) l


    rw [sum_range_succ']
    grind

end

section

open SubspaceSystem.Sub (unitSubmodule mem_iff_apply_unit_mem unit_submodule_mono)
variable {M : RankedSubspaceSystem.{0} K}

/-- A bound on a triangular sum of nonnegative entries gives a small entry inside a prescribed square window. -/
theorem exists_small_entry_of_triangle_sum {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ range T, ∑ s ∈ range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have key : ∑ p ∈ range W ×ˢ range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ range W ×ˢ range W, F (f p) :=
          by grind
      _ = ∑ q ∈ (range W ×ˢ range W).image f, F q := (sum_image (by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    aesop)).symm
      _ ≤ ∑ q ∈ (range T).sigma fun t => range (t + 1), F q := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          grind
      _ ≤ S := by rwa [sum_sigma]
  have lt := sum_lt_sum_of_nonempty (s := range W ×ˢ range W) (by aesop) fun p hp => h p.1 (by simp_all) p.2 (by simp_all)

  rw [← mul_sum, sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (sq_nonneg (W : ℝ))

  grind

/-- Three uniformly integral filtrations whose zero and infinity steps are complementary at the prescribed opposite integer indices. -/
structure IntegralTriple (M : RankedSubspaceSystem.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  zero_integral : IsBoundedIntegralFiltration x₀ R
  second_filtration_is_integral : IsBoundedIntegralFiltration x' R
  one_integral : IsBoundedIntegralFiltration x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace IntegralTriple
variable (T : IntegralTriple M)

def standardTriple (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

/-- The divisor data determined by three integral filtrations at the standard projective points. -/
def tripleDivisorData : DivisorFiltrationData M 3 := ⟨standardTriple K, fun v => by fin_cases v <;> simp [standardTriple, Matrix.det_fin_two], by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [standardTriple] at hvw ⊢, ![T.x₀, T.x', T.x₁], fun _ => T.R, fun v => by
  fin_cases v
  exacts [T.zero_integral, T.second_filtration_is_integral, T.one_integral]⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem monotone_zero_coeff_steps : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem monotone_opposite_coeff_steps : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem triple_total_radius : T.tripleDivisorData.totalWindowRadius = 3 * T.R := by
  simp [DivisorFiltrationData.totalWindowRadius, tripleDivisorData]

/-- Complementarity forces every allowed coefficient intersection to vanish when the length is at most twice the radius. -/
theorem coeff_inf_eq_bot_of_short_length {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by
    norm_cast
    omega
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem swap_matrix_action_reverse (e : ℕ) (y : Fin e → M.W) (i : Fin e) : generated_subspace_action M.W (homogeneousSubstitutionMatrix (standardTriple K 1) e) y i = y i.rev := by
  rw [generated_subspace_action_apply, sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [homogeneousSubstitutionMatrix, standardTriple, rowLinearPolynomial, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := by grind
    simp [homogeneousSubstitutionMatrix, standardTriple, rowLinearPolynomial, this]
  simp

theorem binomial_mul_translation_eq_one (e : ℕ) : binomialCoeffMatrix K e * homogeneousSubstitutionMatrix (standardTriple K 2) e = 1 := by
  ext j k
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e (by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    simp), eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · simp [binomialCoeffMatrix, homogeneousSubstitutionMatrix, standardTriple, rowLinearPolynomial, sub_eq_add_neg]
  · simp [taylor_apply, Fin.val_inj]

theorem sections_le_node_constraints (e : ℕ) : T.tripleDivisorData.divisorConstrainedLevel e ≤ SectionConstraints T.A T.A' T.P e T.R := by
  have statusFlagWeight : ∀ v, T.tripleDivisorData.divisorConstrainedLevel e ≤ (PolynomialFiltrations.coordinateProduct fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (homogeneousSubstitutionMatrix (standardTriple K v) e) := fun v => iInf_le _ v
  have h0 : homogeneousSubstitutionMatrix (standardTriple K 0) e = 1 := by
    ext i j
    simp [homogeneousSubstitutionMatrix, standardTriple, rowLinearPolynomial, Matrix.one_apply, Fin.val_inj]
  intro f hf
  have hv := fun v => Sub.mem_subspace_map.1 (Sub.subspace_le_iff_coe_le.1 (statusFlagWeight v) hf)
  obtain ⟨y₀, h₀, e₀⟩ := hv 0
  obtain ⟨y₁, h₁, e₁⟩ := hv 1
  obtain ⟨y₂, h₂, e₂⟩ := hv 2
  rw [h0, generated_subspace_action_one_apply] at e₀
  subst e₀
  refine Sub.mem_subspace_inf_iff.2 ⟨(mem_coordinate_product_iff _ _).2 fun i => Sub.mem_subspace_inf_iff.2 ⟨(mem_coordinate_product_iff _ _).1 h₀ i, ?_⟩,
    Sub.mem_subspace_pullback.2 ?_⟩
  · have h := (mem_coordinate_product_iff _ _).1 h₁ i.rev
    have hr : (i.rev : ℕ) = e - 1 - i := by grind
    rw [hr] at h
    rw [← e₁, swap_matrix_action_reverse]
    simpa
  · rw [← e₂, ← generated_subspace_action_mul, binomial_mul_translation_eq_one, generated_subspace_action_one_apply]
    refine (mem_coordinate_product_iff _ _).2 fun j => ?_
    have h := (mem_coordinate_product_iff _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    simp_all

def localFiltrationBoxDefect (s d : ℕ) : ℝ := subspaceRank (T.P (T.R - s)) - subspaceRank (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem local_box_defect_nonneg (s d : ℕ) : 0 ≤ T.localFiltrationBoxDefect s d := sub_nonneg.2 (subspace_rank_mono (section_value_le_step _ _))

/-- The sum of the expected step ranks minus the rank of the constrained polynomial section space. -/
def sectionRankDeficit (e : ℕ) : ℝ := ∑ j ∈ range e, subspaceRank (T.x₁.step ((3 * T.R : ℕ) - j)) - subspaceRank (T.tripleDivisorData.divisorConstrainedLevel e)

theorem section_deficit_nonneg_of_le {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.sectionRankDeficit e := by
  rw [sectionRankDeficit, (eq_bot_iff.2 ((T.sections_le_node_constraints e).trans (sections_eq_bot_of_inf_eq_bot (fun i hi => T.coeff_inf_eq_bot_of_short_length he hi) _).le)), subspace_rank_bot, sub_zero]
  exact sum_nonneg fun _ _ => subspace_rank_nonneg _

/-- The sum of local evaluation defects along a diagonal is bounded by the corresponding section rank deficit. -/
theorem sum_box_defects_le_section_deficit (t : ℕ) : ∑ s ∈ range t, T.localFiltrationBoxDefect s (t - s) ≤ T.sectionRankDeficit (2 * T.R + t) := by
  have hS := section_rank_le_sum_value_ranks T.monotone_zero_coeff_steps T.monotone_opposite_coeff_steps (P := T.P) (e := 2 * T.R)
    (fun i hi => T.coeff_inf_eq_bot_of_short_length le_rfl hi) t (T.R : ℤ)
  have hG := subspace_rank_mono (T.sections_le_node_constraints (2 * T.R + t))
  have hP : ∑ s ∈ range t, subspaceRank (T.P (T.R - s)) ≤
      ∑ j ∈ range (2 * T.R + t), subspaceRank (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => subspace_rank_nonneg _)
      (sum_le_sum fun s _ => le_of_eq ?_)
    simp [P]
    ring
  simp only [localFiltrationBoxDefect, sectionRankDeficit, sum_sub_distrib]
  linarith

variable [Infinite K]

/-- A triangular sum of integral filtration step ranks is determined by the squared norm, degree, mass and support radius. -/
theorem sum_triangle_step_ranks_eq {z : M.F} {ρ : ℕ} (hz : IsBoundedIntegralFiltration z ρ) :
    ∑ e ∈ range (2 * ρ), ∑ j ∈ range (e + 1), subspaceRank (z.step (ρ - j)) =
      (radialNorm z ^ 2 + (2 * ρ + 1) * z.slopeMoment + ρ * (ρ + 1) * M.totalValuation) / 2 := by
  let D : DivisorFiltrationData M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.totalWindowRadius = ρ := rfl
  have h2 : ∀ e, subspaceRank (D.divisorConstrainedLevel e) = ∑ j ∈ range e, subspaceRank (z.step (ρ - j)) := fun e => by
    rw [D.generated_rank_eq_sum_fiber_step_ranks hq, generated_fiber_one_eq_input D _ hq, hR]
  calc _ = ∑ e ∈ range (2 * D.totalWindowRadius), subspaceRank (D.divisorConstrainedLevel (e + 1)) := by
        simp_all
    _ = _ := by
      rw [D.sum_generated_ranks_eq_norm_formula hq, generated_fiber_one_eq_input D _ hq, hR]
      aesop

/-- The sum of section rank deficits equals half the difference between the input and divisor fiber squared norms. -/
theorem sum_deficits_eq_norm_sq_difference {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ range (2 * (3 * T.R)), T.sectionRankDeficit (e + 1) = (radialNorm T.x₁ ^ 2 - radialNorm (T.tripleDivisorData.divisorFiltration.evaluationFiber q) ^ 2) / 2 := by
  have h1 := sum_triangle_step_ranks_eq (T.one_integral.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.tripleDivisorData.sum_generated_ranks_eq_norm_formula hq
  rw [T.triple_total_radius] at h2
  have hm : ∑ v, (T.tripleDivisorData.z v).slopeMoment = T.x₁.slopeMoment := by
    rw [Fin.sum_univ_three]
    show T.x₀.slopeMoment + T.x'.slopeMoment + T.x₁.slopeMoment = _
    have h := ValuedFiltration.is_opposite_of_isCompl_on_dense dense_irrational fun a ha => by
      have hc := (Int.ceil_eq_floor_add_one_iff_notMem a).2 fun ⟨i, hi⟩ => ha.ne_int i hi.symm
      have := T.compl ⌈a⌉
      rw [T.zero_integral.1 a, T.second_filtration_is_integral.1 (-a), Int.ceil_neg]
      simp_all
    rw [h.slopeMoment]
    ring
  simp [sectionRankDeficit, sum_sub_distrib]
  grind

end IntegralTriple

end

section

open SubspaceSystem.Sub (unitSubmodule unit_submodule_mono)
variable {M : RankedSubspaceSystem.{0} K} (G : IntegerProjectionGrading M)

private theorem apply_mem_end_image {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {A : M.Sub Unit} {w : M.W} (hw : w ∈ unitSubmodule A) :
    f.1 w ∈ unitSubmodule (A.endomorphismImage f) :=
  Sub.mem_endomorphism_image_iff.2 ⟨fun _ => w, hw, rfl⟩

theorem zero_range_le_subspace (S : M.Sub Unit) : endomorphismImageTop (0 : M.toSubspaceSystem.admissibleEndomorphismAlgebra) ≤ S :=
  (endomorphism_image_eq_bot_iff.2 rfl).trans_le bot_le



/-- The join of both exterior grading tails and the selected boundary intersections in the interior grading interval. -/
def boundaryErrorSpace (shiftedOppositeStep : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.upperGradeSubspace T ⊔ G.lowerGradeSubspace (-T) ⊔ (Ico (-T) T).sup fun i => G.upperGradeSubspace i ⊓ shiftedOppositeStep i

variable {shiftedOppositeStep : ℤ → M.Sub Unit} {T : ℤ}

/-- A vector whose interior projections satisfy the specified subspace conditions lies in the boundary error space. -/
theorem mem_boundary_of_proj_mem {w : M.W} (h : ∀ i ∈ Ico (-T) T, (G.π i).1 w ∈ unitSubmodule (shiftedOppositeStep i)) :
    w ∈ unitSubmodule (boundaryErrorSpace G shiftedOppositeStep T) := by
  have split : (1 - ∑ i ∈ Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (unit_submodule_mono le_sup_left ?_) (unit_submodule_mono le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  · refine unit_submodule_mono (U := endomorphismImageTop _) ?_ (apply_mem_end_image trivial)
    rw [G.endomorphism_image_eq_iSup_grade_images]
    refine iSup_le fun l => ?_
    simp only [sub_mul, one_mul, sum_mul, G.grade_projection_mul_eq_if, sum_ite_eq']
    split_ifs with hl
    · rw [sub_self]
      exact zero_range_le_subspace _
    · rw [sub_zero]
      rcases lt_or_ge l (-T) with h | h
      · exact (G.projection_image_le_lower_grade h).trans le_sup_right
      · exact (G.projection_image_le_upper_grade (by simp_all)).trans le_sup_left
  exact unit_submodule_mono (le_sup (f := fun i => G.upperGradeSubspace i ⊓ shiftedOppositeStep i) hi) ⟨unit_submodule_mono (G.projection_image_le_upper_grade le_rfl) (apply_mem_end_image trivial), h i hi⟩

/-- The difference between the diagonal action and the prescribed weighted sum lies in the boundary error space under the component conditions. -/
theorem diagonal_sum_sub_mem_boundary (h₁ : ∀ i, G.lowerGradeSubspace i ≤ shiftedOppositeStep i) (h₂ : ∀ i, shiftedOppositeStep i ≤ G.lowerGradeSubspace (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Ico (-T) T, ∀ j, f j ∈ unitSubmodule (G.upperGradeSubspace (i + 1)) ∨ f j ∈ unitSubmodule (shiftedOppositeStep i) ∨ b j = c i) :
    (G.gradeScalarEndomorphism c).1 (∑ j, f j) - ∑ j, b j • f j ∈ unitSubmodule (boundaryErrorSpace G shiftedOppositeStep T) := by
  refine mem_boundary_of_proj_mem G fun i hi => ?_
  have hπ : (G.π i).1 ((G.gradeScalarEndomorphism c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g => g.1 (∑ j, f j)) (G.grade_projection_mul_scalar_end c i)
  rw [map_sub, hπ, map_sum, map_sum, smul_sum, ← sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (unit_submodule_mono ((G.image_upper_grade_eq_iSup (G.π i) (i + 1)).trans_le (iSup₂_le fun l hl => by rw [G.mul_eq_zero_of_ne i l (by omega)]; exact zero_range_le_subspace _)) (apply_mem_end_image hj))
  · refine Submodule.smul_mem _ _ (sub_sub_cancel (f j) ((G.π i).1 (f j)) ▸ sub_mem hj ?_)
    refine unit_submodule_mono (h₁ i) (unit_submodule_mono ((G.image_lower_grade_eq_iSup (1 - G.π i) (i + 1)).trans_le (iSup₂_le fun l hl => ?_)) (apply_mem_end_image (unit_submodule_mono (h₂ i) hj)))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.mul_eq_zero_of_ne i l hl.ne', sub_zero]
      exact G.projection_image_le_lower_grade hl
    · rw [G.idem, sub_self]
      exact zero_range_le_subspace _
  simp_all

theorem rank_finset_sup_le_sum {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    subspaceRank (s.sup A) ≤ ∑ j ∈ s, subspaceRank (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subspace_rank_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, sum_insert ha]
    exact (subspace_rank_sup_le_add _ _).trans (by gcongr)

/-- The boundary error rank is bounded by the two exterior tail ranks and the sum of the interior intersection ranks. -/
theorem rank_boundary_error_le :
    subspaceRank (boundaryErrorSpace G shiftedOppositeStep T) ≤
      subspaceRank (G.upperGradeSubspace T) + subspaceRank (G.lowerGradeSubspace (-T)) + ∑ i ∈ Ico (-T) T, subspaceRank (G.upperGradeSubspace i ⊓ shiftedOppositeStep i) :=
  (subspace_rank_sup_le_add _ _).trans (add_le_add (subspace_rank_sup_le_add _ _) (rank_finset_sup_le_sum _ _))

end

section

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Integer binomial coefficients below a prime power are periodic modulo the characteristic with that prime power as period. -/
theorem int_choose_add_prime_pow_cast (m : ℤ) {J n : ℕ} (hn : n < p ^ J) :
    ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum,
    sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  rintro ⟨a, b⟩ hab hSideCondition
  have hab' : a + b = n := by simp_all
  have hb : b ≠ 0 := by aesop
  obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_pow (n := J) (Fact.out : p.Prime) hb (by omega)
  rw [Int.cast_mul, Ring.choose_natCast, hc]
  simp

/-- An integer binomial coefficient below a prime power is unchanged in characteristic p by adding a multiple of that power. -/
theorem int_choose_add_prime_pow_mul_cast (m : ℤ) {J n : ℕ} (hn : n < p ^ J) (k : ℕ) :
    ((Ring.choose (m + (p ^ J * k : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, int_choose_add_prime_pow_cast K p _ hn, ih]

/-- In characteristic p, choosing a multiple of a prime power reduces to choosing from the quotient by that prime power. -/
theorem nat_choose_prime_pow_mul_cast (m j i : ℕ) :
    ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [(CharP.natCast_eq_natCast K p).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, ih, Nat.div_div_eq_div_mul]

/-- The prime power index reduction for binomial coefficients extends to arbitrary integer upper arguments in characteristic p. -/
theorem int_choose_prime_pow_mul_cast (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) = ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have hp := (Fact.out : p.Prime).pos
  have hi : i < p ^ i := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -m ≤ k := ⟨(-m).toNat, Int.self_le_toNat _⟩
  rw [← int_choose_add_prime_pow_mul_cast K p m (by
    rw [pow_add]
    gcongr) k, ← int_choose_add_prime_pow_mul_cast K p (m / (p ^ j : ℕ)) hi k]
  have hLocalDivisibility : m / ((p ^ j : ℕ) : ℤ) + ((p ^ i * k : ℕ) : ℤ)
      = (m + ((p ^ (j + i) * k : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) := by
    rw [pow_add, mul_assoc, Nat.cast_mul (p ^ j),
      Int.add_mul_ediv_left _ _ (by positivity)]
  have h0 : 0 ≤ m + ((p ^ (j + i) * k : ℕ) : ℤ) := by
    have : k ≤ p ^ (j + i) * k := Nat.le_mul_of_pos_left k (pow_pos hp _)
    omega
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hLocalDivisibility, hN, ← Int.natCast_div, Ring.choose_natCast, Ring.choose_natCast]
  simpa using nat_choose_prime_pow_mul_cast K p N j i

end

section

open SubspaceSystem.Sub (unitSubmodule mem_iff_apply_unit_mem unit_submodule_mono)
variable {M : RankedSubspaceSystem.{0} K}


theorem rank_endomorphism_graph_formula (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.endomorphismImage f ≤ P' ⊔ B) :
    ContinuousValuedLattice.rel (P.endomorphismImage f : M.Sub Unit) P' ≤ subspaceRank P - subspaceRank Y + subspaceRank B := by
  have h₁ : ContinuousValuedLattice.rel (P.endomorphismImage f : M.Sub Unit) (Y.endomorphismImage f) = subspaceRank (P.endomorphismImage f) - subspaceRank (Y.endomorphismImage f) := by
    rw [ContinuousValuedLattice.rel, inf_eq_right.2 ((Sub.endomorphism_image_preimage_gc f).monotone_l hY)]
    rfl
  have h₂ : ContinuousValuedLattice.rel (Y.endomorphismImage f : M.Sub Unit) P' ≤ subspaceRank B := by
    refine (ContinuousValuedLattice.rel_le_rel_of_left_le h P').trans ?_
    rw [ContinuousValuedLattice.rel_eq_val_sup_sub, sup_right_comm, sup_idem, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]
    linarith [subspace_rank_sup_le_add P' B]
  linarith [ContinuousValuedLattice.rel_triangle_bound (P.endomorphismImage f : M.Sub Unit) (Y.endomorphismImage f) P', rank_endomorphism_image_rel_le f hY]

theorem truncate_to_integral_step_eq (R : ℕ) (z : M.F) (m : ℤ) :
    (truncateToIntegralFiltration R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [truncateToIntegralFiltration, step_truncate_range]
  norm_cast

theorem round_step_le_of_neg_radius_lt {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (truncateToIntegralFiltration R z).step m ≤ z.step m := by
  rw [truncate_to_integral_step_eq]
  bound

theorem step_le_round_step_of_le_radius {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (truncateToIntegralFiltration R z).step m := by
  rw [truncate_to_integral_step_eq]
  aesop

structure ProjectiveFiltrationModel (M : RankedSubspaceSystem.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : IntegerProjectionGrading M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.upperGradeSubspace i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.lowerGradeSubspace i = L'.step (-(i * h))

namespace ProjectiveFiltrationModel
variable (S : ProjectiveFiltrationModel M)

/-- The rounded scaled base filtration and the shifted rounded opposite filtration have complementary steps at opposite integer thresholds. -/
theorem rounded_scaled_steps_complementary {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((truncateToIntegralFiltration R (Λ • S.L₀)).step m) ((truncateToIntegralFiltration R ((Λ • S.L').translateLevels 1)).step (1 - m)) := by
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by simp]
  rw [truncate_to_integral_step_eq, truncate_to_integral_step_eq]
  split_ifs <;> first
 | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [smul_filtration_step hΛ, step_translate_levels, smul_filtration_step hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  grind

def indexedStep {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : IntegralTriple M :=
  ⟨truncateToIntegralFiltration R (Λ • S.L₀), truncateToIntegralFiltration R ((Λ • S.L').translateLevels 1), truncateToIntegralFiltration R (Λ • S.L₁), R, truncate_to_integral_is_bounded _ _,
    truncate_to_integral_is_bounded _ _, truncate_to_integral_is_bounded _ _, S.rounded_scaled_steps_complementary hΛ R⟩

/-- The opposite filtration step at the negative of the mesh coordinate plus the chosen offset. -/
def shiftedOppositeStep (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

/-- The relative rank discrepancy of the shifted diagonal action is bounded by normalized squared norm loss and the boundary error rank. -/
theorem diagonal_step_rel_le_defect {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (hBaseInfLeTarget : 0 < W) (hWindowLePrimePower : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (statusFlagWeight : v ≠ 0) :
    ContinuousValuedLattice.rel ((S.L₁.step β).endomorphismImage (S.G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (radialNorm (S.indexedStep hΛ R).x₁ ^ 2 - radialNorm ((S.indexedStep hΛ R).tripleDivisorData.divisorFiltration.evaluationFiber v) ^ 2) / 2 / W ^ 2 + subspaceRank (boundaryErrorSpace S.G (S.shiftedOppositeStep θ) N) := by
  set T := S.indexedStep hΛ R
  have hScaleRealPos : (0 : ℝ) < Λ := by positivity
  have hθ := pos_of_mul_pos_right (by rw [← hW]
                                      exact_mod_cast hBaseInfLeTarget) hScaleRealPos.le
  have hThetaLeMesh : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]
                                                           gcongr) hScaleRealPos
  have hWindowLePowerInt : (W : ℤ) ≤ (p ^ q : ℕ) := by omega
  have h₁ : ∀ i, S.G.lowerGradeSubspace i ≤ S.shiftedOppositeStep θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.shiftedOppositeStep θ i ≤ S.G.lowerGradeSubspace (i + 1) := fun i => (S.L'.anti (by push_cast
                                                                                                       linarith)).trans (S.lt (i + 1)).ge
  have hOppositeStepLe : ∀ H ∈ Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.shiftedOppositeStep θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (round_step_le_of_neg_radius_lt (R := R) ((Λ • S.L').translateLevels 1) (by linarith)).trans_eq ?_
    rw [step_translate_levels, smul_filtration_step hΛ, shiftedOppositeStep]
    congr 1
    push_cast
    grind
  set F := ⌊(Λ : ℝ) * β⌋
  have hFloorLeScaledBeta : (F : ℝ) ≤ Λ * β := by bound
  have hScaledBetaLtFloorSucc : (Λ : ℝ) * β < F + 1 := by aesop
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := exists_small_entry_of_triangle_sum (S := (radialNorm T.x₁ ^ 2 - radialNorm (T.tripleDivisorData.divisorFiltration.evaluationFiber v) ^ 2) / 2)
    T.local_box_defect_nonneg hBaseInfLeTarget (show s₀ + 2 * W ≤ 4 * R by omega) (by
      rw [← T.sum_deficits_eq_norm_sq_difference statusFlagWeight, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, sum_range_add]
      exact le_add_of_nonneg_of_le (sum_nonneg fun e he => T.section_deficit_nonneg_of_le (mem_range.1 he)) (sum_le_sum fun t _ => T.sum_box_defects_le_section_deficit (t + 1)))
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _
                                                         omega
  rw [IntegralTriple.localFiltrationBoxDefect, hl] at hc
  have hSourceStepLe : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((smul_filtration_step hΛ S.L₁ _).symm.le.trans (step_le_round_step_of_le_radius _ (by omega)))
    rw [div_le_iff₀ hScaleRealPos]
    push_cast
    linarith
  have hTargetStepLe : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (round_step_le_of_neg_radius_lt (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [smul_filtration_step hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ hScaleRealPos, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hD : ∀ H ∈ Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.upperGradeSubspace (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (round_step_le_of_neg_radius_lt (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [smul_filtration_step hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    field_simp
  have hY : (Val T.A T.A' T.P (2 * T.R + (u + 1)) (F - a)).endomorphismImage (S.G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n)) ≤
      T.P (F - a - (p ^ q * n : ℕ)) ⊔ boundaryErrorSpace S.G (S.shiftedOppositeStep θ) N := by
    rw [Sub.endomorphism_image_le_iff]
    intro x hx
    rw [mem_iff_apply_unit_mem] at hx ⊢
    obtain ⟨f, hf, hs⟩ := hx
    replace hf := mem_constrained_sections_iff.1 hf

    replace hs : ∑ i, f i = x () := (eval_one_action_eq_sum f).symm.trans (congrFun hs ())

    have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    have key := diagonal_sum_sub_mem_boundary S.G h₁ h₂ (f := f) (c := affineBinomialSequence K (-1) (-1) n) (T := N)
      (b := fun j => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
        rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
        · refine .inl (unit_submodule_mono ((T.x₀.anti ?_).trans (hD H hH)) (hf.1 j).1)
          exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
        rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
        · refine .inr (.inr ?_)
          beta_reduce
          have hQ : (0 : ℤ) < (p ^ q : ℕ) := by linarith
          have hLocalDivisibility : ((j : ℕ) : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
            le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
              ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
          rw [← Int.cast_natCast, ← Ring.choose_natCast, int_choose_prime_pow_mul_cast K p, hLocalDivisibility, int_choose_add_prime_pow_mul_cast K p _ hn]
          grind [affineBinomialSequence]

        refine .inr (.inl (unit_submodule_mono ((T.x'.anti ?_).trans (hOppositeStepLe H hH)) (hf.1 j).2))
        exact_mod_cast (by
          grind)
    rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((S.G.gradeScalarEndomorphism _).1 _)]
    exact add_mem (unit_submodule_mono le_sup_left (hf.2 _)) (unit_submodule_mono le_sup_right key)
  have key := rank_endomorphism_graph_formula _ (section_value_le_step _ _) (hY.trans (sup_le_sup_right hTargetStepLe _))
  have mono := ContinuousValuedLattice.rel_le_rel_of_left_le ((Sub.endomorphism_image_preimage_gc (S.G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n))).monotone_l hSourceStepLe)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end ProjectiveFiltrationModel

end

section

open SubspaceSystem.Sub (unitSubmodule mem_iff_apply_unit_mem unit_submodule_mono)
variable {M : RankedSubspaceSystem.{0} K}

theorem dist_shift_one_eq_sqrt_mass (x : M.F) : dist (x.translateLevels 1) x = √M.totalValuation := by
  have h := dist_sq_eq_norm_sq_sub_pairing (x.translateLevels 1) x
  rw [← cone_pairing_self, ← cone_pairing_self, ValuedFiltration.pairing_translate_left, ValuedFiltration.pairing_translate_right, ValuedFiltration.pairing_translate_left,
      ValuedFiltration.slope_moment_translate] at h
  rw [← Real.sqrt_sq dist_nonneg, h, total_valuation_eq_total_mass]
  ring

/-- Two distance bounds from a common reference filtration control half the difference of the squared norms. -/
theorem half_norm_sq_sub_le_of_dist {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (radialNorm x ^ 2 - radialNorm y ^ 2) / 2 ≤ 4 * c * (radialNorm z + 2 * c) := by
  have hc := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ radialNorm w := fun w => dist_nonneg
  have hx' : radialNorm x ≤ radialNorm z + c := by unfold radialNorm
                                                   linarith [dist_triangle x z 0]
  have hy' : radialNorm z - 3 * c ≤ radialNorm y := by unfold radialNorm
                                                       linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (radialNorm z) (3 * c) with h | h
  · nlinarith [h0 z]
  nlinarith

namespace ProjectiveFiltrationModel
variable (S : ProjectiveFiltrationModel M)

/-- For positive mesh and an atomless base law, a sufficiently large cutoff and small nonnegative offsets give arbitrarily small boundary rank. -/
theorem exists_small_boundary_rank (hh : 0 < S.h) (ha : ∀ a, S.L₀.slopeMeasure {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → subspaceRank (boundaryErrorSpace S.G (S.shiftedOppositeStep θ) N) ≤ ε := by
  have hThirdErrorPos : 0 < ε / 3 := by positivity
  obtain ⟨n, hn₀, hn'⟩ := (((ValuedFiltration.tendsto_val_step_nat_atTop S.L₀).eventually (gt_mem_nhds hThirdErrorPos)).and
    ((ValuedFiltration.tendsto_val_step_nat_atTop S.L').eventually (gt_mem_nhds hThirdErrorPos))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have hCutoffMeshGe : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Ico (-(N : ℤ)) N, (subspaceRank (S.L₀.step (i * S.h)) - subspaceRank (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa [f, lattice_val_eq_subspace_rank] using tendsto_finsetSum (Ico (-(N : ℤ)) N) fun i _ =>
      (tendsto_const_nhds (x := subspaceRank (S.L₀.step (i * S.h)))).sub
        ((ValuedFiltration.continuousAt_val_step_of_no_atom S.L₀ (ha (i * S.h))).tendsto.comp
          (by simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)))
  filter_upwards [hf.eventually (gt_mem_nhds hThirdErrorPos)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Ico (-(N : ℤ)) N, subspaceRank (S.G.upperGradeSubspace i ⊓ S.shiftedOppositeStep θ i) ≤ f θ :=
    sum_le_sum fun H _ => by
      rw [S.ge, shiftedOppositeStep]
      have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
      have hm := subspace_rank_modular (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
      rw [eq_bot_iff.2 ((inf_le_inf_right _ inf_le_right).trans (S.compl _).symm.inf_eq_bot.le), subspace_rank_bot] at hm
      linarith [subspace_rank_mono (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]
  have h₁ : subspaceRank (S.G.upperGradeSubspace N) ≤ subspaceRank (S.L₀.step n) := by
    rw [S.ge]
    exact subspace_rank_mono (S.L₀.anti (by simp_all))
  have h₂ : subspaceRank (S.G.lowerGradeSubspace (-N)) ≤ subspaceRank (S.L'.step n) := by
    rw [S.lt]
    exact subspace_rank_mono (S.L'.anti (by simp_all))
  simp only [lattice_val_eq_subspace_rank] at hn₀ hn'
  linarith [rank_boundary_error_le S.G (shiftedOppositeStep := S.shiftedOppositeStep θ) (T := N)]

variable [Infinite K]

/-- Every integral triple has fiber distance from the scaled target bounded by the sum of its three input approximation distances. -/
def HasScaledFiberBound (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : IntegralTriple M, dist (T.tripleDivisorData.divisorFiltration.evaluationFiber v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

/-- The scaled fiber estimate yields an eventual squared norm loss bound growing at most linearly in the scale. -/
theorem exists_linear_norm_loss_bound (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.HasScaledFiberBound v Λ → ∀ᶠ R in atTop,
    (radialNorm (S.indexedStep hΛ R).x₁ ^ 2 - radialNorm ((S.indexedStep hΛ R).tripleDivisorData.divisorFiltration.evaluationFiber v) ^ 2) / 2 ≤ E * Λ := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * √M.totalValuation + 1 := by simp
  refine ⟨4 * B * (radialNorm S.L₁ + 2 * B), fun Λ hΛ hScale hfix => ?_⟩
  open ProjectiveInterpolation in
  filter_upwards [eventually_dist_round_le (Λ • S.L₀), eventually_dist_round_le (Λ • S.L₁),
    eventually_dist_round_le ((Λ • S.L').translateLevels 1)] with R h₀ h₁ h'
  have hf := hfix (S.indexedStep hΛ R)
  dsimp only [indexedStep] at hf ⊢
  have := dist_triangle (truncateToIntegralFiltration R ((Λ • S.L').translateLevels 1)) ((Λ • S.L').translateLevels 1) (Λ • S.L')
  have := dist_shift_one_eq_sqrt_mass (Λ • S.L')
  have := Real.sqrt_nonneg M.totalValuation
  refine (half_norm_sq_sub_le_of_dist (c := B) (by linarith) (by linarith)).trans ?_
  rw [radial_norm_smul]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ B)) (sub_nonneg.2 (by exact_mod_cast hScale))]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Under the scaled fiber bounds, the shifted diagonal step discrepancy is bounded by the boundary error rank alone. -/
theorem diagonal_step_rel_le_boundary {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (statusFlagWeight : v ≠ 0) (hfix : ∀ e, S.HasScaledFiberBound v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ContinuousValuedLattice.rel ((S.L₁.step β).endomorphismImage (S.G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ subspaceRank (boundaryErrorSpace S.G (S.shiftedOppositeStep (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  obtain ⟨E, hE⟩ := S.exists_linear_norm_loss_bound v
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := E * (p : ℝ) ^ (j + a))).div_atTop (ConvolutionApproximation.tendsto_prime_pow_atTop p))) fun m => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := by aesop
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
      (by exact_mod_cast hp.one_lt.le)) (hfix _))
  set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
      (a + m) * n
    with hk
  have h1 : k ≤ p ^ n * k := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have h2 : p ^ n * k ≤ p ^ (a + m) * (p ^ n * k) := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
    push_cast
    field_simp
    ring
  have hrel := S.diagonal_step_rel_le_defect p hΛ (β := β) (q := a + m) (k := k) (n := n) (N := N) (by
    rw [hh]
    push_cast
    grind) hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
      (by omega)) (Nat.lt_pow_self hp.one_lt) rfl (by
    push_cast
    gcongr
    exact Int.le_natAbs.trans (by exact_mod_cast (by omega : N.natAbs ≤ p ^ n * k))) (by
    rw [Int.abs_eq_natAbs]
    omega) statusFlagWeight
  have hIndexShift := hR₀ (p ^ (a + m) * (p ^ n * k)) (by omega)
  have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 =
      E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    grind
  have loss := div_le_div_of_nonneg_right hIndexShift (sq_nonneg ((p ^ m : ℕ) : ℝ))
  grind

theorem valuation_node_pairing_bound {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.slopeMeasure {a} = 0) {v : K × K} (statusFlagWeight : v ≠ 0)
    (hfix : ∀ e, S.HasScaledFiberBound v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).endomorphismImage (S.G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  let θ := fun a : ℕ => 1 / (p : ℝ) ^ (j + a)
  let t := β - n * S.h
  have hpos (a : ℕ) : 0 < θ a := by
    have hp := (Fact.out : p.Prime).pos
    positivity
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa only [θ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      ((ConvolutionApproximation.tendsto_prime_pow_atTop p).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine ContinuousValuedLattice.le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.exists_small_boundary_rank (by simpa [hh, θ] using hpos 0) ha (half_pos hε)
  have hleft : Tendsto (fun a => t - θ a) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub hθ,
      .of_forall fun a => sub_lt_self _ (hpos a)⟩
  have hstep := (ValuedFiltration.tendsto_val_step_nhdsWithin_left S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (hstep.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have hrel := S.diagonal_step_rel_le_boundary p hh statusFlagWeight hfix n a β N
  refine (ContinuousValuedLattice.rel_triangle_bound _ (S.L₁.step (t - θ a)) _).trans ?_
  rw [ContinuousValuedLattice.rel_eq_val_sup_sub (S.L₁.step (t - θ a)) (S.L₁.step t),
    sup_eq_left.2 (S.L₁.anti (sub_le_self _ (hpos a).le))]
  grind

end ProjectiveFiltrationModel

end

section

open SubspaceSystem.Sub (unitSubmodule mem_iff_apply_unit_mem unit_submodule_mono)
variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open AtomlessApproximation (standardTriple standard_triple_eq_map_prime prime_point_one)

variable {L : OnePoint K → DigitFiltration M}

open Classical in
/-- The convolution of a projective family's prime power scaled standard triple evaluates at one to its scaled section at one. -/
theorem conv_scaled_triple_at_one (hL : IsProjectiveFiltrationFamily p L) (e : ℕ) :
    projectiveConv p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have h := projective_conv_prime_nodes_smul p L (primePointEmbedding p ((1 : ZMod p) : OnePoint (ZMod p))) (standardTriple (ZMod p)) e
  rw [(down_prime_point_embedding p e _).1, ← standard_triple_eq_map_prime, hL.conv_triple_eq_self, prime_point_one] at h
  simp_all

/-- The distance from the triple divisor fiber to the scaled section at one is bounded by the three input approximation distances. -/
theorem dist_triple_fiber_scaled_le (hL : IsProjectiveFiltrationFamily p L) (e : ℕ) (T : IntegralTriple M) : dist (T.tripleDivisorData.divisorFiltration.evaluationFiber (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → DigitFiltration M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have hFiberCardOrComparison : projectiveConv p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.tripleDivisorData.divisorFiltration.evaluationFiber (1, 1) := by
    refine projective_conv_eq_divisor_fiber p _ z _ T.tripleDivisorData ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] (by aesop) (fun v => by
      fin_cases v <;> simp [IntegralTriple.tripleDivisorData, IntegralTriple.standardTriple, DivisorFiltrationData.windowLogLinearForm, toRealCoordinates]) fun v => by
      fin_cases v <;> simp [IntegralTriple.tripleDivisorData, z]
  rw [← hFiberCardOrComparison]
  nth_rw 1 [← conv_scaled_triple_at_one p hL e]
  refine (dist_projective_conv_le p _ z _ _).trans_eq ?_
  simp [z, add_assoc]

end

section

variable {M : RankedSubspaceSystem.{0} K}

/-- The endomorphism maps every integer filtration step into the step lowered by the prescribed natural number. -/
def HasFiltrationShift (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop := ∀ j, (P j).endomorphismImage f ≤ P (j - n)

namespace HasFiltrationShift
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra}

theorem trivialObject : HasFiltrationShift P 0 1 := fun j => by rw [(P j).endomorphism_image_one, Nat.cast_zero, sub_zero]

theorem inducedConstruction : HasFiltrationShift P n 0 := fun j => (P j).endomorphism_image_zero.trans_le bot_le

theorem add (hf : HasFiltrationShift P n f) (hg : HasFiltrationShift P n g) : HasFiltrationShift P n (f + g) :=
  fun j => ((P j).endomorphism_image_add_le_sup f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : HasFiltrationShift P n f) : HasFiltrationShift P n (c • f) := fun j =>
  (Sub.endomorphism_image_smul_le c f _).trans (hf j)

theorem mul (hf : HasFiltrationShift P m f) (hg : HasFiltrationShift P n g) : HasFiltrationShift P (m + n) (f * g) := fun j => by
  rw [(P j).endomorphism_image_mul, show j - ((m + n : ℕ) : ℤ) = j - n - m by omega]
  exact (Sub.endomorphism_image_mono f (hg j)).trans (hf (j - n))
end HasFiltrationShift

theorem binomial_weight_zero (a b : ℤ) : affineBinomialSequence K a b 0 = 1 :=
  funext fun i => by delta affineBinomialSequence
                     simp

theorem negative_binomial_succ (n : ℕ) : affineBinomialSequence K (-1) 0 (n + 1) = affineBinomialSequence K (-1) (-1) n + affineBinomialSequence K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta affineBinomialSequence
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

/-- The positive binomial weight at a successor index is a negative convolution of preceding positive and negative binomial weights. -/
theorem positive_binomial_succ_convolution (n : ℕ) : affineBinomialSequence K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ range (n + 1), affineBinomialSequence K 1 1 a * affineBinomialSequence K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta affineBinomialSequence
  rw [eq_neg_of_add_eq_zero_right v.symm]
  simp

end

end BinomialFiltrationBounds

section

open Matrix
variable {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem IsProjectiveFiltrationFamily.valuation_node_pairing_bound {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L) (ha : HasAtomlessPrimeLaws p L) (j : ℕ)
    (G : IntegerProjectionGrading M)
    (hG : ∀ i : ℤ, G.upperGradeSubspace i = (L (0 : K)).step (i / p ^ j) ∧
      G.lowerGradeSubspace i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n)) ≤
      (L (1 : K)).step (β - n / p ^ j) := by
  have h0 := AtomlessApproximation.prime_point_zero (K := K) p
  have a0 : ∀ a, (L (0 : K)).slopeMeasure {a} = 0 := fun a => by rw [← h0]
                                                                 bound
  have o := hL.opposite_pairs (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  rw [h0, AtomlessApproximation.prime_point_infty] at o
  let S : BinomialFiltrationBounds.ProjectiveFiltrationModel M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => o.isCompl_steps_of_atomless_level (a0 a), by aesop, by aesop⟩
  rw [← mul_one_div]
  exact S.valuation_node_pairing_bound p rfl a0 (v := (1, 1)) (by simp) (BinomialFiltrationBounds.dist_triple_fiber_scaled_le p hL) n β
omit [IsAlgClosed K] in
/-- The negative shifted binomial bounds imply both the negative unshifted and the positive shifted diagonal filtration bounds. -/
theorem binomial_shift_bounds_of_negative (G : IntegerProjectionGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K 1 1 n)) ≤ P (j - n) := by
  open BinomialFiltrationBounds in
  refine ⟨fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => rw [binomial_weight_zero, G.grade_scalar_endomorphism_one]
              exact HasFiltrationShift.trivialObject
    | succ n => rw [negative_binomial_succ, G.grade_scalar_endomorphism_add]
                exact HasFiltrationShift.add (fun j => (h n j).trans (anti (by omega))) (h (n + 1))
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [binomial_weight_zero, G.grade_scalar_endomorphism_one]
                exact HasFiltrationShift.trivialObject
      | succ n =>
        rw [positive_binomial_succ_convolution, G.grade_scalar_endomorphism_smul]
        refine HasFiltrationShift.smul _ (sum_induction _ (fun g => HasFiltrationShift P (n + 1) (G.gradeScalarEndomorphism g))
          (fun a b ha hb => G.grade_scalar_endomorphism_add a b ▸ ha.add hb) ((by simpa using G.grade_scalar_endomorphism_smul 0 0) ▸ HasFiltrationShift.inducedConstruction) fun a ha => ?_)
        have ha := mem_range.1 ha
        have := HasFiltrationShift.mul (ih a (by omega)) (h (n + 1 - a))
        rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.grade_scalar_endomorphism_mul] at this

end

namespace FlagDecomposition

section

variable {M : RankedSubspaceSystem.{0} K} (G : IntegerProjectionGrading M) {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra}

theorem mul_eq_sum_grade_blocks (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero]
  refine endomorphism_eq_zero_of_rank_tendsto G.tendsto_rank_one_sub_sum_projections ((eventually_ge_atTop s).mono fun t ht => ?_)
  have he : f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [sum_subset ht fun c _ hc => h c hc, mul_sub, sub_mul, mul_one, mul_sum, sum_mul]
  rw [he]
  exact (endomorphism_rank_mul_le_factors _ _).1.trans (endomorphism_rank_mul_le_factors _ _).2

theorem mul_eq_zero_of_proj_products_eq_zero (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  simpa using mul_eq_sum_grade_blocks G ∅ fun c _ => h c

theorem mul_eq_mul_proj_mul_of_unique (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (mul_eq_sum_grade_blocks G {c} fun d hd => h d (notMem_singleton.1 hd)).trans (sum_singleton _ _)

theorem proj_mul_eq_zero_of_not_mem_support {s : Set ℤ} (h : endomorphismImageTop f ≤ endomorphismImageTop (G.uniformEventProb s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (end_image_le_idem_image_iff (G.grade_set_projection_idempotent s)).1 h, ← mul_assoc, IntegerProjectionGrading.uniformEventProb, IntegerProjectionGrading.grade_projection_mul_scalar_end]
  simp_all

theorem proj_mul_eq_zero_of_range_le_lower {c a : ℤ} (h : endomorphismImageTop f ≤ G.lowerGradeSubspace c) (ha : c ≤ a) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_not_mem_support G (h.trans (G.lower_grade_subspace_eq_proj_image c).le) (by simp_all)


/-- Left and right diagonal multiplication scales each projected block by the product of the corresponding diagonal entries. -/
theorem proj_mul_diagonal_mul_eq_smul (φ ψ : ℤ → K) (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (a b : ℤ) :
    G.π a * (G.gradeScalarEndomorphism φ * f * G.gradeScalarEndomorphism ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp [← mul_assoc, G.grade_projection_mul_scalar_end]
  rw [mul_assoc _ (G.gradeScalarEndomorphism ψ), G.grade_scalar_end_mul_projection, mul_smul_comm, smul_smul]

theorem diagonal_stabilizes_upper_flag (φ : ℤ → K) (j : ℤ) : Stab (G.gradeScalarEndomorphism φ) (G.upperGradeSubspace j) := by
  refine G.grade_scalar_stabilizes_of_projections (fun i => ?_) φ
  show (G.upperGradeSubspace j).endomorphismImage (G.π i) ≤ G.upperGradeSubspace j
  rw [G.image_upper_grade_eq_iSup]
  refine iSup₂_le fun l hl => ?_
  rw [G.grade_projection_mul_eq_if]
  split_ifs
  exacts [G.projection_image_le_upper_grade (by omega), (endomorphism_image_eq_bot_iff.2 rfl).trans_le bot_le]

theorem reverse_lower_flag_eq_upper (i : ℤ) : G.reverseIntegerGrading.lowerGradeSubspace i = G.upperGradeSubspace (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.projection_image_le_upper_grade (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [IntegerProjectionGrading.reverseIntegerGrading]))
theorem diagonal_reverse_eq (φ : ℤ → K) : G.reverseIntegerGrading.gradeScalarEndomorphism φ = G.gradeScalarEndomorphism fun i => φ (-i - 1) := G.reverseIntegerGrading.endomorphism_ext_mul_grade_right fun i => by
  simp [IntegerProjectionGrading.grade_scalar_end_mul_projection, IntegerProjectionGrading.reverseIntegerGrading]

/-- The rank drop between consecutive upper flag steps is the rank of the corresponding graded projection. -/
theorem upper_flag_rank_sub_succ_eq_proj_rank (i : ℤ) : subspaceRank (G.upperGradeSubspace i) - subspaceRank (G.upperGradeSubspace (i + 1)) = subspaceRank (endomorphismImageTop (G.π i)) := by
  simp only [G.upper_grade_subspace_eq_proj_image, rank_endomorphism_image_eq]
  rw [eq_add_of_sub_eq (G.grade_tail_projection_sub_succ i),
    endomorphism_rank_add_of_orthogonal (G.idem i) (G.grade_set_projection_idempotent (Set.Ici (i + 1))) (by simp [IntegerProjectionGrading.uniformEventProb, IntegerProjectionGrading.grade_projection_mul_scalar_end])
      (by simp [IntegerProjectionGrading.grade_set_projection_mul_grade])]
  ring

section Pair
variable {G} {G' : IntegerProjectionGrading M} (h : ∀ i, G'.lowerGradeSubspace i = G.lowerGradeSubspace i)
include h

theorem old_proj_mul_new_eq_zero_of_lt {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  proj_mul_eq_zero_of_range_le_lower G ((G'.projection_image_le_lower_grade hab).trans (h a).le) le_rfl

private theorem new_proj_mul_old_eq_zero_of_lt {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  proj_mul_eq_zero_of_range_le_lower G' ((G.projection_image_le_lower_grade (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem proj_mul_new_proj_mul_proj (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (mul_eq_mul_proj_mul_of_unique G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [old_proj_mul_new_eq_zero_of_lt h hd]
  · simp [mul_assoc, new_proj_mul_old_eq_zero_of_lt h hd]

variable {u w : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem flag_change_inv_mul_eq_one (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.endomorphism_ext_mul_grade_right fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, proj_mul_new_proj_mul_proj h]


end Pair

end

section

variable {M : RankedSubspaceSystem.{0} K}

/-- An invertible triangular flag change maps the upper flag to the prescribed flag and satisfies the binomial shift bound. -/
structure IsTriangularFlagChange (G : IntegerProjectionGrading M) (P : ℤ → M.Sub Unit) (u w : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop where
  anti : Antitone P
  valuation_node_pairing_bound : ∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.upperGradeSubspace i).endomorphismImage u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  inverse_upper_triangular : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

/-- Sums the products obtained by placing diagonal binomial operators on both sides of the given endomorphism. -/
def binomialOperator (G : IntegerProjectionGrading M) (u : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (n : ℕ) : M.toSubspaceSystem.admissibleEndomorphismAlgebra :=
  ∑ p ∈ antidiagonal n, G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 p.1) * u * G.gradeScalarEndomorphism (affineBinomialSequence K 1 0 p.2)

variable {G : IntegerProjectionGrading M} {P : ℤ → M.Sub Unit} {u w : M.toSubspaceSystem.admissibleEndomorphismAlgebra}

/-- The projected block of the binomial operator is the original block scaled by the binomial coefficient of the grade difference. -/
theorem proj_binomial_operator_eq_choose (n : ℕ) (a b : ℤ) :
    G.π a * binomialOperator G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  simp [binomialOperator, mul_sum, sum_mul, proj_mul_diagonal_mul_eq_smul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all (-a) b), sum_smul]
  simp [affineBinomialSequence]

namespace IsTriangularFlagChange
variable (h : IsTriangularFlagChange G P u w)
include h

theorem proj_binomial_operator_eq_zero_of_lt (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * binomialOperator G u n * G.π b = 0 := by
  rw [proj_binomial_operator_eq_choose]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem inv_binomial_operator_maps_upper_flag (n : ℕ) (j : ℤ) : (G.upperGradeSubspace j).endomorphismImage (w * binomialOperator G u n) ≤ G.upperGradeSubspace (j - n) := by
  rw [Sub.endomorphism_image_mul, ← Sub.endomorphism_image_one (G.upperGradeSubspace (j - n)), ← h.inv_mul, Sub.endomorphism_image_mul, h.flag]
  refine Sub.endomorphism_image_mono w (Sub.endomorphism_image_sum_le_of_forall fun p hp => ?_)
  calc _ = (((G.upperGradeSubspace j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K 1 0 p.2))).endomorphismImage u).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 p.1)) := by
          simp [Sub.endomorphism_image_mul]
    _ ≤ (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 p.1)) :=
          h.flag j ▸ Sub.endomorphism_image_mono _ (Sub.endomorphism_image_mono _ (diagonal_stabilizes_upper_flag G _ j))
    _ ≤ P (j - p.1) := h.valuation_node_pairing_bound _ _
    _ ≤ P (j - n) := h.anti (by have := mem_antidiagonal.1 hp
                                omega)

theorem proj_inv_binomial_operator_offdiag_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * binomialOperator G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine proj_mul_eq_zero_of_not_mem_support G ((?_ : _ ≤ G.upperGradeSubspace (b - n)).trans (G.upper_grade_subspace_eq_proj_image _).le) (by simp; omega)
    rw [endomorphism_image_mul_eq]
    exact (Sub.endomorphism_image_mono _ (G.projection_image_le_upper_grade le_rfl)).trans (h.inv_binomial_operator_maps_upper_flag n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine mul_eq_zero_of_proj_products_eq_zero G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.inverse_upper_triangular a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.proj_binomial_operator_eq_zero_of_lt n (by omega), mul_zero]

private theorem proj_inv_mul_eq_of_upper_support {c : ℤ} {X : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  mul_eq_mul_proj_mul_of_unique G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.inverse_upper_triangular c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem proj_flag_change_inv_diag (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.proj_inv_mul_eq_of_upper_support (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

/-- Composing two blocks through the indicated intermediate grade gives the binomial multiple of the full block. -/
theorem proj_flag_change_mul_eq_choose (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * binomialOperator G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.proj_inv_mul_eq_of_upper_support (X := binomialOperator G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.proj_binomial_operator_eq_zero_of_lt n (by omega)],
      h.proj_flag_change_inv_diag, ← mul_assoc, proj_binomial_operator_eq_choose, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * binomialOperator G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        simp_all
    _ = G.π a * (u * w) * binomialOperator G u n * G.π b := by
        rw [← mul_eq_mul_proj_mul_of_unique G (b - n) fun d hd => by rw [mul_assoc, h.proj_inv_binomial_operator_offdiag_zero n hd, mul_zero]]
        rfl
    _ = _ := by rw [h.mul_inv, mul_one, proj_binomial_operator_eq_choose]

/-- There exists an endomorphism whose projected blocks are scaled by powers of the parameter according to their index differences. -/
theorem exists_endomorphism_with_blocks (α : K) : ∃ f : M.toSubspaceSystem.admissibleEndomorphismAlgebra,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.mul_eq_zero_of_ne a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.mul_eq_zero_of_ne a b hab.ne', h.up a b hab]
  · refine ⟨G.gradeScalarEndomorphism (fun i => α ^ (-i)) * u * G.gradeScalarEndomorphism (fun i => α ^ i), fun a b => ?_⟩
    rw [proj_mul_diagonal_mul_eq_smul]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem add_scale_distrib {f : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have unitPaddedProduct : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [unitPaddedProduct]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine G.endomorphism_ext_grade_blocks fun a b => ?_
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact mul_eq_zero_of_proj_products_eq_zero G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  rw [(mul_eq_sum_grade_blocks G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (mem_image.2 ⟨(c - a).toNat, mem_range.2 (by omega), by omega⟩)), sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, sum_smul]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range_succ_iff.1 hm
  have hb := h.proj_flag_change_mul_eq_choose (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [unitPaddedProduct, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
end IsTriangularFlagChange

structure PrimalDigitRealization (G : IntegerProjectionGrading M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) (u : K → M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.upperGradeSubspace i).endomorphismImage (u 1) = P i
  partitionStabilizer : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, IsSplitBy (P i) (G.lowerGradeSubspace i) T) → ∀ l, Stab (U l) T

theorem exists_ext_lifted_lines (G : IntegerProjectionGrading M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lowerGradeSubspace i))
    (k : ∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, PrimalDigitRealization G P U u := by
  obtain ⟨G', hDepthLeOutside, hlt⟩ : ∃ G' : IntegerProjectionGrading M, (∀ i, G'.upperGradeSubspace i = P i) ∧ ∀ i, G'.lowerGradeSubspace i = G.lowerGradeSubspace i := by
    have hFlagStepRankEq : ∀ i, subspaceRank (P i) = subspaceRank (G.upperGradeSubspace i) := fun i => by
      linarith [rank_add_rank_of_is_compl (c i), rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level i)]
    have small : ∀ H : IntegerProjectionGrading M, Tendsto (fun i => subspaceRank (H.upperGradeSubspace i)) atTop (𝓝 0) := fun H => by
      simpa only [H.iInf_upper_grade_eq_bot, lattice_val_eq_subspace_rank, subspace_rank_bot] using NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone H.upper_grade_subspace_antitone
    refine IntegerProjectionGrading.exists_projection_grading_of_chains anti G.lower_grade_subspace_monotone c ?_ ?_ (by simpa only [hFlagStepRankEq, upper_flag_rank_sub_succ_eq_proj_rank G] using G.sq)
    · refine top_le_iff.1 (le_of_eventually_le_sup_rank_zero (small G.reverseIntegerGrading) (.of_forall fun i => ?_))
      rw [IntegerProjectionGrading.reverse_grading_upper_eq_lower, ← (c (-i)).sup_eq_top]
      exact sup_le_sup_right (le_iSup P (-i)) _
    · exact NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto (small G)
        (.of_forall fun i => (subspace_rank_mono (iInf_le P i)).trans (hFlagStepRankEq i).le))
  obtain ⟨u₀, hu⟩ := G.exists_endomorphism_of_grade_components G'.π
  obtain ⟨w₀, hw⟩ := G'.exists_endomorphism_of_grade_components G.π
  have h : IsTriangularFlagChange G P u₀ w₀ :=
    ⟨anti, k, fun i => by
        have hComplementRank := rank_add_rank_of_is_compl (G'.isCompl_steps_of_atomless_level i)
        rw [hlt i] at hComplementRank
        rw [← hDepthLeOutside]
        refine eq_of_le_of_rank_ge ?_ ?_
        · rw [G.image_upper_grade_eq_iSup]
          exact iSup₂_le fun l hl => by rw [hu]
                                        exact (endomorphism_image_mul_le_left _ _).trans (G'.projection_image_le_upper_grade hl)
        · calc subspaceRank (G'.upperGradeSubspace i) = subspaceRank (((G.upperGradeSubspace i).endomorphismImage u₀).endomorphismImage w₀) := by
                rw [← Sub.endomorphism_image_mul, flag_change_inv_mul_eq_one hlt hu hw, Sub.endomorphism_image_one]
                linarith [rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level i)]
            _ ≤ _ := rank_endomorphism_image_le _ _, flag_change_inv_mul_eq_one (fun i => (hlt i).symm) hw hu,
      flag_change_inv_mul_eq_one hlt hu hw, fun _ _ hab => by rw [mul_assoc, hu, ← mul_assoc, old_proj_mul_new_eq_zero_of_lt hlt hab, zero_mul],
      fun a b hab => mul_eq_zero_of_proj_products_eq_zero G' fun d => by
        rcases le_or_gt d b with hd | hd
        · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.mul_eq_zero_of_ne a d (by omega)]
        · simp [mul_assoc, new_proj_mul_old_eq_zero_of_lt hlt hd],
      fun a => by rw [mul_assoc, hu, ← mul_assoc, proj_mul_new_proj_mul_proj hlt]⟩
  choose U hU using fun l : ℕ => G.exists_endomorphism_of_grade_components fun j => G.π (j - l) * u₀
  choose f hf using h.exists_endomorphism_with_blocks
  refine ⟨U, f, G.endomorphism_ext_mul_grade_right fun i => by simp [hU, h.diag],
    fun i l => G.endomorphism_ext_mul_grade_right fun j => ?_, fun α i l => by simp_all, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.add_scale_distrib hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.grade_projection_mul_eq_if]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.mul_eq_zero_of_ne _ _ (by omega), zero_mul, zero_mul]
  · rw [show f 1 = u₀ from G.endomorphism_ext_grade_blocks fun a b => by simp_all]
    exact h.flag i
  · refine G.stabilizes_of_all_grade_blocks fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((((G'.stabilizes_projections_iff_splits T).2 fun i => by rw [hDepthLeOutside, hlt]
                                                                                           aesop) b).mul (hT b)))

end

end FlagDecomposition

section

open Matrix
variable [Infinite K] {M : RankedSubspaceSystem.{0} K}

omit [Infinite K] in
/-- A pair of complementary flag descriptions and binomial shift bounds yield an action preserving every simultaneously split graded subspace. -/
theorem exists_sl2_action_of_complementary_flags (G : IntegerProjectionGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.lowerGradeSubspace i))
    (c₂ : ∀ i, IsCompl (P i) (G.upperGradeSubspace (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).endomorphismImage (G.gradeScalarEndomorphism (affineBinomialSequence K 1 1 n)) ≤ P (j - n)) :
    ∃ S : GradedRootOperators M, S.toIntegerProjectionGrading = G ∧ (∀ i, (G.upperGradeSubspace i).endomorphismImage (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, IsSplitBy (P i) (G.lowerGradeSubspace i) T) →
        (∀ i, IsSplitBy (P i) (G.upperGradeSubspace (-i)) T) → S.IsEndomorphismStable T := by
  have hl := FlagDecomposition.reverse_lower_flag_eq_upper G
  obtain ⟨U, u, hu⟩ := FlagDecomposition.exists_ext_lifted_lines G anti c₁ k₁
  obtain ⟨V, v, statusFlagWeight⟩ := FlagDecomposition.exists_ext_lifted_lines G.reverseIntegerGrading anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [FlagDecomposition.diagonal_reverse_eq]
    convert k₂ n j using 4
    grind [affineBinomialSequence]
  refine ⟨⟨G, U, V, u, v, hu.zero, statusFlagWeight.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, statusFlagWeight.add, fun i => by rw [hu.flag, ← G.reverse_grading_upper_eq_lower, statusFlagWeight.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.partitionStabilizer T hπ h₁ l, statusFlagWeight.partitionStabilizer T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  on_goal 1 => have := statusFlagWeight.deg (-i - l - 1) l
  on_goal 2 => have := statusFlagWeight.low β (-i - l - 1) l
  on_goal 3 => have := statusFlagWeight.up β (-i - 1) (-j - 1) (by omega)
  all_goals dsimp only [IntegerProjectionGrading.reverseIntegerGrading] at this
            try ring_nf at this ⊢
            simp_all

end

end Shukta.DigitFiltrations

end
end
end

section
section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.RationalFiltrationFamilies
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
open AtomlessApproximation (standardTriple standard_triple_eq_map_prime standard_triple_card prime_point_zero prime_point_one)

open ValuedFiltration in
/-- Half-step rounding at scale Q introduces distance at most half the square root of the ambient rank divided by Q. -/
theorem dist_rescale_le_of_rounded_steps {L} [NormalizedCompleteValuedLattice L] {x w : ValuedFiltration L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(totalValuation L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a ↦ by
    rw [smul_filtration_step (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a ↦ by field_simp
  refine (dist_le_of_mutual_translate_le (δ := 1 / (2 * Q)) (by positivity) (fun a ↦ ?_) (fun a ↦ ?_)).trans_eq (by ring)
  all_goals simp only [step, step_translate_levels]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem stabilizes_zero_filtration_step (S : GradedRootOperators M) a : S.IsEndomorphismStable ((0 : DigitFiltration M).step a) := by
  rw [ValuedFiltration.zero_filtration_step]
  split_ifs <;> simp [GradedRootOperators.IsEndomorphismStable, Stab, SubspaceSystem.Sub.endomorphism_image_bot]

/-- Rescaling the action filtrations preserves their reconstruction from the rational triple. -/
theorem rescaled_section_at_rational_triple (S : SpecialLinearFiltrationAction M) j s :
    projectiveConv p ((standardTriple (ZMod p)).map (primePointEmbedding p)) (fun v ↦ ((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration v) (primePointEmbedding p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration (primePointEmbedding p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := S.conv_smul_box_eq p (standardTriple (ZMod p)) (fun _ ↦ 0) (fun _ _ a ↦ stabilizes_zero_filtration_step S.toGradedRootOperators a) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ rfl) s
  obtain ⟨d, φ⟩ := uniform_limit_lower_and_map (standardTriple (ZMod p)) 1 (by norm_num [standard_triple_card]) le_rfl
  have d₁ : limitScore (standardTriple (ZMod p)) (fun _ ↦ (1 : ℝ≥0)) = 1 := by norm_num [standard_triple_card] at d; exact d
  rw [d₁, show limitPointMap (standardTriple (ZMod p)) (fun _ ↦ (1 : ℝ≥0)) = id from
    φ (by rw [show uniformLimitScore (standardTriple (ZMod p)) 1 = 1 from d₁]; exact one_pos)] at h
  simp only [one_smul, box_zero_right, projective_conv_zero, id_eq] at h
  have h' := projective_conv_prime_nodes_smul p (fun v ↦ ((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration v) (primePointEmbedding p s) (standardTriple (ZMod p)) j
  simp only [smul_inv_smul₀ hq, (down_prime_point_embedding p j s).1, h] at h'
  rw [h', inv_smul_smul₀ hq]

open OnePoint Finset in
/-- Approximates an algebraic line system L at scale p ^ j by a compatible section system S. -/
theorem exists_approx_section_system {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L) (ha : HasAtomlessPrimeLaws p L) j :
    ∃ S : SpecialLinearFiltrationAction M, (∀ y, IsTripleCompatible L y → ∀ a, S.IsEndomorphismStable (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration (primePointEmbedding p s)) (L (primePointEmbedding p s)) ≤ 3 / 2 * √M.totalValuation / p ^ j := by
  have a₀ := prime_point_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := prime_point_one (K := K) p ▸ ha (1 : ZMod p)
  have o₀ := prime_point_zero (K := K) p ▸ hL.opposite_pairs (0 : ZMod p) infty (coe_ne_infty _)
  have o₁ := prime_point_one (K := K) p ▸ hL.opposite_pairs (1 : ZMod p) infty (coe_ne_infty _)
  have o₂ := prime_point_zero (K := K) p ▸ prime_point_one (K := K) p ▸ hL.opposite_pairs (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, ps⟩ := exists_grading_of_opposite_filtrations o₀ (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have hU := fun i : ℤ ↦ lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i ↦ (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h ↦ by gcongr
  have k := hL.valuation_node_pairing_bound p ha j G fun i ↦ ⟨ge i, hU i⟩
  obtain ⟨k₁, k₂⟩ := binomial_shift_bounds_of_negative G P anti fun n i ↦ by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, h₀, u, hst⟩ := exists_sl2_action_of_complementary_flags G P anti (fun i ↦ by rw [hU]; exact o₁.isCompl_steps_of_atomless_level (a₁ _))
    (fun i ↦ by rw [ge, Int.cast_neg, neg_div]; exact o₂.isCompl_steps_of_atomless_level (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.exists_approx_section_system
  subst h₀
  refine ⟨S, fun y hy a ↦ hst _ (fun i ↦ ps _ (hy.2.1 a) i) (fun i ↦ ?_) (fun i ↦ ?_), fun s ↦ ?_⟩
  · rw [hU]
    exact (o₁.is_split_element_iff_step_decomposition _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (o₂.is_split_element_iff_step_decomposition _).1 (hy.1 a).symm _ (a₁ _)
  have flag : ∀ x w : DigitFiltration M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.totalValuation / p ^ j := fun x w hw ↦ by
    have := dist_rescale_le_of_rounded_steps (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a ↦ by simpa using hw a
    rwa [show totalValuation (DigitSubspace M) = M.totalValuation from RankedSubspaceSystem.total_valuation_eq_total_mass, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ standardTriple K,
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration v) (L v) ≤ 1 / 2 * √M.totalValuation / p ^ j := fun v hv ↦ by
    simp only [standardTriple, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> refine flag _ _ fun a ↦ ?_
    · rw [S.section_zero_eq_base]; exact ge _
    · rw [S.section_one_step, u]
    · rw [S.section_infty_eq_opposite]
      show S.toIntegerProjectionGrading.lowerGradeSubspace (-⌈a - 1 / 2⌉) = _
      rw [hU, Int.cast_neg, neg_div, neg_neg]
      try rfl
  rw [← rescaled_section_at_rational_triple, ← hL.conv_triple_eq_self s, ← standard_triple_eq_map_prime p]
  refine (dist_projective_conv_le p _ _ _ _).trans ((sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [standard_triple_card, nsmul_eq_mul]
  push_cast
  ring
/-- Records exact convolution identities over prime-field points and compatibility with the test filtrations. -/
structure HasExactRationalFiltration (L : OnePoint K → DigitFiltration M) (Y : Set (DigitFiltration M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → DigitFiltration M), (∀ v ∈ C, y (primePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (primePointEmbedding p v) = ω v) → ∀ s,
      projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L v ⊞₂ y v) (primePointEmbedding p s) =
        limitScore C ω • L (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s)

structure HasNearbyRationalFiltration (L : OnePoint K → DigitFiltration M) (Y : Set (DigitFiltration M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → DigitFiltration M), (∀ v ∈ C, y (primePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (primePointEmbedding p v) = ω v) → ∀ s,
      dist (projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L v ⊞₂ y v) (primePointEmbedding p s))
        (limitScore C ω • L (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + limitScore C ω) * ε

variable {p}

/-- Exact rational filtration identities follow from approximate identities at every positive tolerance. -/
theorem HasExactRationalFiltration.of_forall_pos_approximation {L : OnePoint K → DigitFiltration M} {Y : Set (DigitFiltration M)} (h : ∀ ε > 0, HasNearbyRationalFiltration p L Y ε) : HasExactRationalFiltration p L Y :=
  ⟨fun C y hy ω w hw s ↦ dist_le_zero.1 (ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε ↦ (h ε hε).fibre C y hy ω w hw s))⟩

theorem HasExactRationalFiltration.approx {L L' : OnePoint K → DigitFiltration M} {Y} {ε} (h : HasExactRationalFiltration p L' Y)
    (hd : ∀ s, dist (L' (primePointEmbedding p s)) (L (primePointEmbedding p s)) ≤ ε) : HasNearbyRationalFiltration p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (primePointEmbedding p t) ⊞₂ z) (a • L (primePointEmbedding p t) ⊞₂ z) ≤ a * ε := by
    refine (dist_box_le_sum_dist _ z _ z).trans ?_
    rw [dist_self, add_zero, dist_scale_cone_points]
    gcongr
    exact hd t
  refine ⟨fun C y hy ω w hw s ↦ ?_⟩
  rw [add_mul]
  refine (dist_triangle_left _ _ (projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L' v ⊞₂ y v) (primePointEmbedding p s))).trans
    (add_le_add ((dist_projective_conv_le p _ _ _ _).trans ?_) ?_)
  · rw [Finset.sum_map, Finset.sum_mul]
    gcongr with v hv
    simpa [hw v hv] using step _ _ v
  · rw [h.fibre C y hy ω w hw s]
    exact step _ _ _

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
/-- Scaling the weights by a prime power scales the total weight and preserves the selected point when the total is positive. -/
theorem rational_weights_prime_pow_mul C (ω : OnePoint (ZMod p) → ℝ≥0) j :
    limitScore C (fun v ↦ p ^ j * ω v) = p ^ j * limitScore C ω ∧
      (0 < limitScore C ω → limitPointMap C (fun v ↦ p ^ j * ω v) = limitPointMap C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := limit_score_and_map_prime_mul (p := p) C fun v ↦ (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos ↦ ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

/-- Inverse prime-power rescaling preserves exact rational filtration identities. -/
theorem HasExactRationalFiltration.rescale_rational_family {L : OnePoint K → DigitFiltration M} {Y} (h : HasExactRationalFiltration p L Y) j :
    HasExactRationalFiltration p (fun v ↦ ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s ↦ ?_⟩
  obtain ⟨d, f⟩ := rational_weights_prime_pow_mul (p := p) C (fun v ↦ c * ω v) j
  rw [show (fun v ↦ (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v ↦ mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v ↦ c * ω v) (fun v ↦ w v * c) (fun v hv ↦ by rw [hw v hv, mul_comm]) s]
  rcases eq_zero_or_pos (limitScore C fun v ↦ c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end Shukta.DigitFiltrations.RationalFiltrationFamilies
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations Matrix
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- Proves the exact convolution-splitting identity for a line system L when M.totalValuation = 1. -/
theorem conv_smul_line_box_eq (hM : M.totalValuation = 1) {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → DigitFiltration M) (hy : ∀ v ∈ C, IsTripleCompatible L (y (primePointEmbedding p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (primePointEmbedding p v) = ω v)
    s :
    projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L v ⊞₂ y v) (primePointEmbedding p s) =
      limitScore C ω • L (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s) := by
  refine (RationalFiltrationFamilies.HasExactRationalFiltration.of_forall_pos_approximation (Y := {y | IsTripleCompatible L y}) fun ε hε ↦ ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', hd, hc⟩ := IsProjectiveFiltrationFamily.exists_atomless_approximation p hM hL (half_pos hε)
  have lim : Tendsto (fun j : ℕ ↦ (3 / 2 * √M'.totalValuation / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds (half_pos hε))).exists
  obtain ⟨S, hS, hd'⟩ := RationalFiltrationFamilies.exists_approx_section_system p hL' ha' j
  have hT : RationalFiltrationFamilies.HasExactRationalFiltration p S.projectiveOrbitFiltration (RankedSubspaceSystem.mapFiltration φ hφ '' {y | IsTripleCompatible L y}) :=
    ⟨fun C y hy ω w hw s ↦ S.conv_smul_box_eq p C y (fun v hv ↦ by obtain ⟨x, hx, e⟩ := hy v hv; rw [← e]; exact hS _ (hc x hx)) ω w hw s⟩
  have H := (hT.rescale_rational_family j).approx (L := fun v ↦ RankedSubspaceSystem.mapFiltration φ hφ (L v)) fun s ↦
    (dist_triangle _ _ _).trans ((add_le_add ((hd' s).trans hj) (hd s)).trans_eq (add_halves ε))
  exact ⟨fun C y hy ω w hw s ↦ by
    simpa only [← map_filtration_smul, ← map_filtration_convolution, projective_conv_map_hom, (RankedSubspaceSystem.isometry_map_filtration φ hφ).dist_eq] using
      H.fibre C (fun v ↦ RankedSubspaceSystem.mapFiltration φ hφ (y v)) (fun v hv ↦ ⟨_, hy v hv, rfl⟩) ω w hw s⟩

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
namespace ProjectiveSupportLimits
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (Λ : IsAdmissibleReindexing K)

theorem smul_scaled_round_eq_round f (x : DigitFiltration M) : Λ.Q f • IndexedConvolution.indexedStep Λ f x = truncateToIntegralFiltration (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [IndexedConvolution.indexedStep, smul_smul, mul_inv_cancel₀ (Λ.frobenius_Q_pos f).ne', one_smul]

private theorem tendsto_const_smul_filtration {a : ℝ≥0} {u : ℕ → DigitFiltration M} {y} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n ↦ a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [dist_scale_cone_points] using hu.const_mul (a : ℝ)

private theorem first_row_annihilates_point_vector (u : OnePoint K) : projectiveChartMatrix u 0 0 * (toRealCoordinates u).1 + projectiveChartMatrix u 0
    1 * (toRealCoordinates u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [projectiveChartMatrix, toRealCoordinates]

private theorem projective_kernel_vector_ne_zero (t : OnePoint K) : firstRowKernelVector (projectiveChartMatrix t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [firstRowKernelVector, projectiveChartMatrix, Prod.ext_iff]

private theorem first_row_kernel_vector_ne_zero {u t : OnePoint K} (h : u ≠ t) :
    projectiveChartMatrix u 0 0 * (firstRowKernelVector (projectiveChartMatrix t)).1 + projectiveChartMatrix u 0 1 * (firstRowKernelVector (projectiveChartMatrix t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [firstRowKernelVector, projectiveChartMatrix, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M)

def mapGenerated f := (Λ.Q f)⁻¹ • (scaledDivisorData Λ N z f).divisorFiltration.toCompletedFiltration Λ f

theorem eval_normalized_level_support f s : (mapGenerated Λ N z f).evaluationFiber s = convApprox Λ N z s f := by
  rw [mapGenerated, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, FiniteGradedFamilyFiltration.eval_to_completed_filtration, convApprox]

open CompletedFamilyFiltration in
theorem rounded_level_is_objective_support (f : ℕ) : IsDegreeRealizingFiltration N (fun v ↦ IndexedConvolution.indexedStep Λ f (z v)) (mapGenerated Λ N z f) := by
  classical
  have hScaledTwistIdentity : Λ.Q f • frobeniusAction^[f] (mapGenerated Λ N z f) = (scaledDivisorData Λ N z f).divisorFiltration.toCompletedFiltration Λ 0 := by
    refine completed_filtration_ext_eval _ _ fun s ↦ ?_
    rw [evaluation_fiber_smul_of_ne_zero, ProjectiveSupportLimits.eval_iterate_forward_twist, eval_normalized_level_support, convApprox, smul_smul,
      mul_inv_cancel₀ (Λ.frobenius_Q_pos f).ne', one_smul, IsAdmissibleReindexing.inverse_iterate_apply_up, FiniteGradedFamilyFiltration.eval_to_completed_filtration]
    simp
  have H := DivisorFiltrationData.is_filtration_degree_support (scaledDivisorData Λ N z f) Λ (N.image (Λ.inverseIterate f))
      (fun v ↦ Λ.Q f • IndexedConvolution.indexedStep Λ f (z (Λ.up f v)))
    (fun v ↦ ((N.image (Λ.inverseIterate f)).equivFin.symm v : OnePoint K))
    (fun v ↦ ⟨fun statusFlagWeight ↦ ⟨(N.image (Λ.inverseIterate f)).equivFin ⟨v, statusFlagWeight⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.inverseIterate f)).equivFin.symm w).2⟩)
    (fun v ↦ first_row_annihilates_point_vector _) (fun v ↦ (smul_scaled_round_eq_round Λ f _).symm)
  rw [← hScaledTwistIdentity] at H
  exact ProjectiveSupportLimits.objective_support_of_iterate_twist f H

omit [Infinite K] in
theorem matrix_kernel_eval_eq (c : FiniteGradedFamilyFiltration M) s : c.evaluationFiber (firstRowKernelVector (projectiveChartMatrix s)) = c.evaluationFiber (toRealCoordinates s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : firstRowKernelVector (projectiveChartMatrix (OnePoint.infty : OnePoint K)) = (-1 : K) • toRealCoordinates OnePoint.infty := by
      simp [firstRowKernelVector, projectiveChartMatrix, toRealCoordinates]
    refine ValuedFiltration.ext (funext fun a ↦ ?_)
    simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2, h]
    exact SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ (by norm_num)
  | coe a => simp [firstRowKernelVector, projectiveChartMatrix, toRealCoordinates]

omit [Infinite K] in
theorem config_regular_at_off_support {s : OnePoint K} (hs : s ∉ N) f :
    (scaledDivisorData Λ N z f).IsOffDivisor (firstRowKernelVector (projectiveChartMatrix (Λ.inverseIterate f s))) := by
  classical
  refine ⟨projective_kernel_vector_ne_zero _, fun v ↦ ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.inverseIterate f)).equivFin.symm v).2
  show projectiveChartMatrix _ 0 0 * _ + projectiveChartMatrix _ 0 1 * _ ≠ 0
  refine first_row_kernel_vector_ne_zero ?_
  rw [← hwv]
  exact fun e ↦ hs (ProjectiveSupportLimits.injective_inverse_point_twist f e ▸ hw)

/-- At an off-support point, the normalized support inner product divided by the parameter is bounded by the corresponding scaled local pairing. -/
theorem div_inner_le_level_local_pairing (h2 : 2 ≤ N.card) {s} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    f (c : FiniteGradedFamilyFiltration M) :
    conePairing (mapGenerated Λ N z f) (c.toCompletedFiltration Λ f) / ξ ≤ CompletedFamilyFiltration.asymptoticJetPairing s (ξ⁻¹ • convApprox Λ N z s f) (c.toCompletedFiltration Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.frobenius_Q_pos f
  have hcard : (N.image (Λ.inverseIterate f)).card = N.card :=
    Finset.card_image_of_injective _ (ProjectiveSupportLimits.injective_inverse_point_twist f)
  have key := generic_pairing_div_le_slope_pairing (scaledDivisorData Λ N z f) (by rw [hcard]; exact h2)
      (by rw [projective_chart_det_eq_one]; exact one_ne_zero)
    (config_regular_at_off_support Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [matrix_kernel_eval_eq] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.frobenius_Q_pos f).ne']
  rw [mapGenerated, cone_pairing_smul_left, FiniteGradedFamilyFiltration.inner_to_completed_filtration, FiniteGradedFamilyFiltration.pairing_to_completed_filtration, convApprox, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

end ProjectiveSupportLimits
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- A completed family filtration built using the Frobenius twist over a perfect field. -/
abbrev FrobeniusFamilyFiltration M := CompletedFamilyFiltration (IsAdmissibleReindexing.frobeniusAction K p) M
open IsAdmissibleReindexing in
def complexPlaceFourierKernel (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) : FrobeniusFamilyFiltration p M :=
  haveI : Nonempty (FrobeniusFamilyFiltration p M) := ⟨0⟩
  limUnder atTop fun f ↦ ((frobeniusAction K p).Q f)⁻¹ • (scaledDivisorData (frobeniusAction K p) N z f).divisorFiltration.toCompletedFiltration (frobeniusAction K p) f
variable (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M)
open IsAdmissibleReindexing in
/-- The normalized finite supports converge to the projective support. -/
theorem tendsto_normalized_projective_support : Tendsto (fun f ↦ ((frobeniusAction K p).Q f)⁻¹ •
    (scaledDivisorData (frobeniusAction K p) N z f).divisorFiltration.toCompletedFiltration (frobeniusAction K p) f) atTop (𝓝 (complexPlaceFourierKernel p N z)) :=
  (PolynomialFiltrations.ProjectiveSupportLimits.cauchySeq_objective_supports (fun f ↦ ProjectiveSupportLimits.rounded_level_is_objective_support _ N z f)
    fun v _ ↦ IndexedConvolution.tendsto_scaled_round p (z v)).tendsto_limUnder
theorem eval_projective_support_eq_section (s : OnePoint K) : (complexPlaceFourierKernel p N z).evaluationFiber s = projectiveConv p N z s := by
  have hf : LipschitzWith 1 (fun ξ : FrobeniusFamilyFiltration p M ↦ ξ.evaluationFiber s) := LipschitzWith.mk_one fun ξ η ↦ CompletedFamilyFiltration.dist_triple_fiber_scaled_le ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendsto_normalized_projective_support p N z)).congr
    fun f ↦ ProjectiveSupportLimits.eval_normalized_level_support _ N z f s) (tendsto_conv_approx p N z s)
theorem projective_limit_is_objective_support : CompletedFamilyFiltration.IsDegreeRealizingFiltration N z (complexPlaceFourierKernel p N z) :=
  PolynomialFiltrations.ProjectiveSupportLimits.is_objective_support_of_tendsto (fun f ↦ ProjectiveSupportLimits.rounded_level_is_objective_support _ N z f)
    (fun v _ ↦ IndexedConvolution.tendsto_scaled_round p (z v)) (tendsto_normalized_projective_support p N z)
theorem norm_projective_support_eq_section_norm (s : OnePoint K) : radialNorm (complexPlaceFourierKernel p N z) = radialNorm (projectiveConv p N z s) := by
  rw [← eval_projective_support_eq_section p N z s, CompletedFamilyFiltration.norm_completed_filtration_eval]
open CompletedFamilyFiltration in
/-- For two distinct points the projective support is the constant filtration given by the convolution of the two tests. -/
theorem projective_support_pair_eq_const_box [DecidableEq (OnePoint K)] {a b} (h : a ≠ b) :
    complexPlaceFourierKernel p {a, b} z = constantLift _ (z a ⊞₂ z b) :=
  completed_filtration_ext_eval _ _ fun s ↦ by rw [eval_projective_support_eq_section, projective_conv_pair p z s h, eval_const_filtration]
open CompletedFamilyFiltration in
/-- At two distinct points, the sum of local pairings minus degree is bounded by the inner product with the constant convolution of the tests. -/
theorem two_pairings_sub_degree_le_inner {a b : OnePoint K} (h : a ≠ b) (x y : DigitFiltration M) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ - ξ.degreeDefect ≤ conePairing ξ (constantLift _ (x ⊞₂ y)) := by
  classical
  have H := (projective_limit_is_objective_support p {a, b} fun v ↦ if v = a then x else y).le ξ hξ
  rw [projective_support_pair_eq_const_box p _ h] at H
  simpa [divisorDegree, Finset.sum_pair h, h.symm] using H
open RankedSubspaceSystem in
theorem projective_support_hom {M'} (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := M') (φ.app Unit A) = subspaceRank A) :
    complexPlaceFourierKernel p N (fun v ↦ mapFiltration φ hφ (z v)) = (complexPlaceFourierKernel p N z).hom φ hφ :=
  CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s ↦ by rw [eval_projective_support_eq_section, projective_conv_map_hom, CompletedFamilyFiltration.hom_evaluation_fiber, eval_projective_support_eq_section]
open CompletedFamilyFiltration ValuedFiltration in
/-- Adding scaled copies of a common compatible direction to the tests convolves the support with the constant filtration scaled by the sum of weights. -/
theorem projective_support_box_common_direction {n n' : DigitFiltration M} (hn : IsOppositeFiltration n n') (hk : ∀ v ∈ N, IsSplitAlongFiltration n n' (z v)) (a : OnePoint K → ℝ≥0) :
    complexPlaceFourierKernel p N (fun v ↦ z v ⊞₂ a v • n) = complexPlaceFourierKernel p N z ⊞₂ constantLift _ ((∑ v ∈ N, a v) • n) := by
  have hUniformUpperOrConvexity : ∑ v ∈ N, conePairing (z v) n ≤ conePairing (complexPlaceFourierKernel p N z) (constantLift _ n) := by
    rw [cone_pairing_comm, ← filtration_objective_const]; exact (projective_limit_is_objective_support p N z).le _ (by simp [HasFiniteFiltrationDegree, extended_degree_const_filtration])
  refine completed_filtration_ext_eval _ _ fun s ↦ ?_
  rw [eval_box_of_inner_le _ _ s ?_, eval_projective_support_eq_section, eval_projective_support_eq_section, eval_const_filtration, projective_conv_box_smul_common p N z s hn hk a]
  rw [eval_const_filtration, eval_projective_support_eq_section, const_filtration_smul, cone_pairing_smul_right, cone_pairing_smul_right]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hUniformUpperOrConvexity) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v statusFlagWeight ↦ (IsOppositeFiltration.is_split_along_iff_flat_locus hn).1 (hk v statusFlagWeight))
  linarith [sum_pairing_le_projective_conv p N z s n', IsOppositeFiltration.pairing_opposite_add_nonpos hn (projectiveConv p N z s)]

/-- At an off-support point, the support inner product divided by a suitable positive parameter is bounded by the scaled local pairing. -/
theorem div_support_inner_le_off_point_pairing (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : FrobeniusFamilyFiltration p M) : conePairing (complexPlaceFourierKernel p N z) η / ξ ≤ CompletedFamilyFiltration.asymptoticJetPairing s (ξ⁻¹ • projectiveConv p N z s) η := by
  choose f hf c _ hc _ using fun n : ℕ ↦ CompletedFamilyFiltration.exists_common_high_level_filtration η η (Nat.one_div_pos_of_nat (n := n)) n
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have hc : Tendsto (fun n ↦ (c n).toCompletedFiltration _ (f n)) atTop (𝓝 η) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hc n)) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact le_of_tendsto_of_tendsto' ((PolynomialFiltrations.ProjectiveSupportLimits.ultralimit_extensionality ((tendsto_normalized_projective_support p N z).comp hf) hc).div_const _)
    (PolynomialFiltrations.ProjectiveSupportLimits.tendsto_normalized_cone_jet_pairing s (ProjectiveSupportLimits.tendsto_const_smul_filtration (a := ξ⁻¹) ((tendsto_conv_approx p N z s).comp hf)) hc)
    fun n ↦ ProjectiveSupportLimits.div_inner_le_level_local_pairing _ N z h2 hs hξ h0 (f n) (c n)
/-- Reducing a projective support and rebuilding it from reduced tests gives a squared distance bounded by the increase in squared norm. -/
theorem dist_reduced_support_sq_le {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') :
    dist ((complexPlaceFourierKernel p N z).inducedRankedMorphism d) (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)) ^ 2 ≤
      radialNorm (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)) ^ 2 - radialNorm (complexPlaceFourierKernel p N z) ^ 2 := by
  have H := projective_limit_is_objective_support p N z
  obtain ⟨hfin, hWitnessQuantitativeBound⟩ := CompletedFamilyFiltration.filtration_objective_le_reduced N z d H.fin
  have hs := (projective_limit_is_objective_support p N fun v ↦ d.actOnFiltration2 (z v)).two_objective_sub_norm_sq_le hfin
  rw [(CompletedFamilyFiltration.inner_le_reduction_inner_norm_eq (complexPlaceFourierKernel p N z) (complexPlaceFourierKernel p N z) d).2] at hs
  linarith [H.eq]
open Function CompletedFamilyFiltration in
/-- Off the selected point set, the inner product of the two reduced evaluations admits the stated bound in terms of the support norms. -/
private theorem off_point_reduction_inner_ge {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : radialNorm (complexPlaceFourierKernel p N z) ^ 2 - (N.card - 2) * (radialNorm (complexPlaceFourierKernel p N z) *
      (radialNorm (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)) - radialNorm (complexPlaceFourierKernel p N z))) ≤
        conePairing (d.actOnFiltration2 (projectiveConv p N z s)) (((complexPlaceFourierKernel p N z).inducedRankedMorphism d).evaluationFiber s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have centeredFiberComparison := div_support_inner_le_off_point_pairing p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (complexPlaceFourierKernel p N z)
  rw [cone_pairing_self, div_le_iff₀ hcpos] at centeredFiberComparison
  have e : ∀ v ∈ N, update z s (c⁻¹ • projectiveConv p N z s) v = z v := fun v statusFlagWeight ↦
    update_of_ne (by rintro rfl; exact hs statusFlagWeight) _ _
  have H := projective_limit_is_objective_support p N z
  have D1 := PolynomialFiltrations.ProjectiveSupportLimits.filtration_objective_insert hs e (complexPlaceFourierKernel p N z)
  obtain ⟨hfin, hWitnessQuantitativeBound⟩ := filtration_objective_le_reduced (insert s N) (update z s (c⁻¹ • projectiveConv p N z s)) d H.fin
  have D2 := PolynomialFiltrations.ProjectiveSupportLimits.filtration_objective_insert hs (fun v statusFlagWeight ↦ congrArg d.actOnFiltration2 (e v statusFlagWeight)) ((complexPlaceFourierKernel p N z).inducedRankedMorphism d)
  simp only [update_self] at D1 D2
  have cf := slope_pairing_le_fiber_pairing (ξ := (complexPlaceFourierKernel p N z).inducedRankedMorphism d) (s := s) (z := d.actOnFiltration2 (c⁻¹ • projectiveConv p N z s))
  rw [d.filtration_morphism_smul, cone_pairing_smul_left, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (projective_limit_is_objective_support p N fun v ↦ d.actOnFiltration2 (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (abs_cone_pairing_le_mul_norm ((complexPlaceFourierKernel p N z).inducedRankedMorphism d) (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)))
  rw [(inner_le_reduction_inner_norm_eq (complexPlaceFourierKernel p N z) (complexPlaceFourierKernel p N z) d).2] at hcs
  rw [d.filtration_morphism_smul] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
/-- Off the selected set of at least three points, a bound on the reduced section norm gives equality with the reduced original section. -/
theorem section_reduction_eq_of_norm_le {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h3 : 3 ≤ N.card) {s} (hs : s ∉ N)
    (h : radialNorm (projectiveConv p N (fun v ↦ d.actOnFiltration2 (z v)) s) ≤ radialNorm (projectiveConv p N z s)) :
    d.actOnFiltration2 (projectiveConv p N z s) = projectiveConv p N (fun v ↦ d.actOnFiltration2 (z v)) s := by
  have he := le_antisymm h (norm_conv_le_norm_conv_map p N z s d s)
  have hip := off_point_reduction_inner_ge p N z d h3 hs
  have h2 := dist_reduced_support_sq_le p N z d
  have h1 := dist_sq_eq_norm_sq_sub_pairing (d.actOnFiltration2 (projectiveConv p N z s)) (((complexPlaceFourierKernel p N z).inducedRankedMorphism d).evaluationFiber s)
  rw [d.morphism_filtration_norm, CompletedFamilyFiltration.norm_completed_filtration_eval, (CompletedFamilyFiltration.inner_le_reduction_inner_norm_eq (complexPlaceFourierKernel p N z) (complexPlaceFourierKernel p N z) d).2, norm_projective_support_eq_section_norm p N z s] at h1
  rw [norm_projective_support_eq_section_norm p N z s, norm_projective_support_eq_section_norm p N _ s, he] at hip h2
  have hD : (complexPlaceFourierKernel p N z).inducedRankedMorphism d = complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v) := by
    rw [← dist_le_zero]; nlinarith
  rw [← eval_projective_support_eq_section p N (fun v ↦ d.actOnFiltration2 (z v)) s, ← hD, ← dist_le_zero]
  nlinarith
end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → DigitFiltration M} {n n' : ℝ} {w w' : FrobeniusFamilyFiltration p M}

/-- The filtrations at distinct selected points are opposite and all have the same norm. -/
structure IsEqualNormOppositeFamily (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (n : ℝ) : Prop where
  opposite_pairs : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ValuedFiltration.IsOppositeFiltration (z a) (z b)
  norm : ∀ a ∈ N, radialNorm (z a) = n
omit [Infinite K] in
theorem IsEqualNormOppositeFamily.mono (h : IsEqualNormOppositeFamily N z n) (hT : T ⊆ N) : IsEqualNormOppositeFamily T z n :=
  ⟨fun a ha b hb hab ↦ h.opposite_pairs a (hT ha) b (hT hb) hab, fun a ha ↦ h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem common_norm_nonneg_of_nonempty (h : IsEqualNormOppositeFamily N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ radial_norm_nonneg _

private theorem projective_degree_objective_eq (ξ : FrobeniusFamilyFiltration p M) : CompletedFamilyFiltration.divisorDegree N z ξ = ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing v (z v) ξ - ξ.degreeDefect := rfl

open CompletedFamilyFiltration in
theorem local_pairing_le_mul_norm s (x : DigitFiltration M) (ξ : FrobeniusFamilyFiltration p M) : asymptoticJetPairing s x ξ ≤ radialNorm x * radialNorm ξ :=
  (slope_pairing_le_fiber_pairing ξ s x).trans <| (le_abs_self _).trans <|
    (abs_cone_pairing_le_mul_norm x (ξ.evaluationFiber s)).trans_eq (by rw [norm_completed_filtration_eval])

open CompletedFamilyFiltration in
theorem real_filtration_degree_smul (a : ℝ≥0) (ξ : FrobeniusFamilyFiltration p M) : degreeDefect (a • ξ) = a * ξ.degreeDefect := by
  unfold degreeDefect
  rw [extended_filtration_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]

open Classical Finset CompletedFamilyFiltration in
private theorem IsEqualNormOppositeFamily.comparison_bound_of_compatibility (h : IsEqualNormOppositeFamily N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    radialNorm (complexPlaceFourierKernel p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * radialNorm (complexPlaceFourierKernel p N z) -
      asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z)) ≤ (N.card - 2) * n * radialNorm (complexPlaceFourierKernel p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * radialNorm (complexPlaceFourierKernel p N z) - asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z) := by
  have H := projective_limit_is_objective_support p N z
  have hb' := mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := add_sum_erase N (fun v ↦ asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z)) ha
  have h2 := add_sum_erase (N.erase a) (fun v ↦ asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z)) hb'
  have h3 := two_pairings_sub_degree_le_inner p hab (z a) (z b) H.fin
  have h0 : constantLift (IsAdmissibleReindexing.frobeniusAction K p) (0 : DigitFiltration M) = 0 := by
    rw [← radial_norm_eq_zero_iff, ← norm_completed_filtration_eval _ OnePoint.infty, eval_const_filtration, radial_norm_zero]
  rw [show z a ⊞₂ z b = 0 from h.opposite_pairs a ha b hb hab, h0, cone_pairing_zero_right] at h3
  have heq := H.eq
  refine ⟨?_, fun v hv ↦ sub_nonneg.2 (h.norm v (mem_of_mem_erase (mem_of_mem_erase hv)) ▸ local_pairing_le_mul_norm v (z v) _)⟩
  rw [projective_degree_objective_eq] at heq
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hb',
    card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

/-- An equal-norm opposite family with at least two points has support norm at most its common norm times the point count minus two. -/
theorem IsEqualNormOppositeFamily.support_norm_le_card_sub_two_mul (h : IsEqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    radialNorm (complexPlaceFourierKernel p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := common_norm_nonneg_of_nonempty h ⟨a, ha⟩
  have := h.comparison_bound_of_compatibility ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

/-- A finite-degree filtration has the given norm, saturates each local pairing, and has degree twice the squared norm. -/
structure IsOppositeFamilyExtremizer (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (n : ℝ) (w : FrobeniusFamilyFiltration p M) :
    Prop where
  fin : w.HasFiniteFiltrationDegree
  norm : radialNorm w = n
  con : ∀ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing v (z v) w = n ^ 2
  dg : w.degreeDefect = 2 * n ^ 2
theorem IsOppositeFamilyExtremizer.mono (h : IsOppositeFamilyExtremizer N z n w) (hT : T ⊆ N) : IsOppositeFamilyExtremizer T z n w :=
  ⟨h.fin, h.norm, fun v statusFlagWeight ↦ h.con v (hT statusFlagWeight), h.dg⟩

theorem IsOppositeFamilyExtremizer.evaluationFiber (h : IsOppositeFamilyExtremizer N z n w) {v} (statusFlagWeight : v ∈ N) (hn : radialNorm (z v) = n) :
    w.evaluationFiber v = z v := by
  have h1 := h.con v statusFlagWeight ▸ CompletedFamilyFiltration.slope_pairing_le_fiber_pairing w v (z v)
  have hd := dist_sq_eq_norm_sq_sub_pairing (w.evaluationFiber v) (z v)
  rw [CompletedFamilyFiltration.norm_completed_filtration_eval, h.norm, hn, cone_pairing_comm] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem coe_nat_sub_two_of_two_le {k} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

open Finset in
private theorem IsEqualNormOppositeFamily.level_pairing_eq_scaled_value (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : radialNorm (complexPlaceFourierKernel p N z) = (N.card - 2) * n) {v} (statusFlagWeight : v ∈ N) :
    CompletedFamilyFiltration.asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z) = n * radialNorm (complexPlaceFourierKernel p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    one_lt_card.1 (by rw [card_erase_of_mem statusFlagWeight]; omega : 1 < (N.erase v).card)
  have hMemAfterErasePair := mem_erase.2 ⟨(ne_of_mem_erase hb).symm,
    mem_erase.2 ⟨(ne_of_mem_erase ha).symm, statusFlagWeight⟩⟩
  obtain ⟨h1, h2⟩ := h.comparison_bound_of_compatibility (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have e : radialNorm (complexPlaceFourierKernel p N z) ^ 2 = (N.card - 2) * n * radialNorm (complexPlaceFourierKernel p N z) := by rw [hS]; ring
  have := (sum_eq_zero_iff_of_nonneg h2).1 (by linarith [sum_nonneg h2]) v hMemAfterErasePair
  linarith

/-- Equality in the support norm bound for an opposite family with at least three points yields an extremizing filtration. -/
theorem IsEqualNormOppositeFamily.exists_extremizer_of_support_bound (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ radialNorm (complexPlaceFourierKernel p N z)) : ∃ w : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer N z n w := by
  have H := projective_limit_is_objective_support p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.support_norm_le_card_sub_two_mul (by omega)) hS
  have hDiagonalOrDecayFormula : (complexPlaceFourierKernel p N z).degreeDefect = 2 * (n * radialNorm (complexPlaceFourierKernel p N z)) := by
    have heq := H.eq
    rw [projective_degree_objective_eq, Finset.sum_congr rfl fun v statusFlagWeight ↦ h.level_pairing_eq_scaled_value h3 hnorm statusFlagWeight, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • complexPlaceFourierKernel p N z, H.fin.smul _, ?_, fun v statusFlagWeight ↦ ?_, ?_⟩
  on_goal 1 => rw [radial_norm_smul]
  on_goal 2 => rw [CompletedFamilyFiltration.completed_filtration_pairing_smul, h.level_pairing_eq_scaled_value h3 hnorm statusFlagWeight]
  on_goal 3 => rw [real_filtration_degree_smul, hDiagonalOrDecayFormula]
  all_goals rw [hnorm, NNReal.coe_inv, coe_nat_sub_two_of_two_le (by omega)]; field_simp

/-- A quadratic bound on a test filtration and a matching objective lower bound give a squared norm lower bound for the support. -/
theorem sq_mul_le_support_norm_sq {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) (c : ℝ≥0) {r : ℝ} (h₁ : radialNorm ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ CompletedFamilyFiltration.divisorDegree N z ξ) : c ^ 2 * r ≤ radialNorm (complexPlaceFourierKernel p N z) ^ 2 := by
  have H := (projective_limit_is_objective_support p N z).two_objective_sub_norm_sq_le (hξ.smul c)
  rw [CompletedFamilyFiltration.filtration_objective_smul, radial_norm_smul] at H
  nlinarith [sq_nonneg (dist (c • ξ) (complexPlaceFourierKernel p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

/-- For an equal-norm opposite family, the support is the extremizing filtration scaled by the point count minus two. -/
theorem IsOppositeFamilyExtremizer.projective_support_eq_smul_extremizer (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    complexPlaceFourierKernel p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((projective_limit_is_objective_support p N z).saturated_eq_of_le_of_rank_le (hw.fin.smul _) ?_).symm
  rw [CompletedFamilyFiltration.filtration_objective_smul, radial_norm_smul, projective_degree_objective_eq, Finset.sum_congr rfl hw.con, Finset.sum_const, nsmul_eq_mul, hw.dg, hw.norm, coe_nat_sub_two_of_two_le h2]
  nlinarith [pow_le_pow_left₀ (radial_norm_nonneg _) (h.support_norm_le_card_sub_two_mul h2) 2]

open CompletedFamilyFiltration in
theorem IsOppositeFamilyExtremizer.upperRayWithBot (hw : IsOppositeFamilyExtremizer N z n w) {v} (statusFlagWeight : v ∈ N) (hn : radialNorm (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ 1) η :
    (1 - θ) * conePairing w η ≤ asymptoticJetPairing v (z v) η - asymptoticJetPairing v (θ • z v) η := by
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := dist_sq_eq_norm_sq_sub_pairing (θ • z v) (z v)
    rw [radial_norm_smul, hn, cone_pairing_smul_left, cone_pairing_self, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have hScaledPairingBound : asymptoticJetPairing v (θ • z v) w ≤ θ * n ^ 2 := (slope_pairing_le_fiber_pairing w v _).trans_eq <| by
    rw [hw.evaluationFiber statusFlagWeight hn, cone_pairing_smul_left, cone_pairing_self, hn]
  have hPairingEstimate := slope_pairing_difference_sqrt_bound (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v statusFlagWeight]
    nlinarith)
  rw [hdist, hw.norm] at hPairingEstimate
  exact le_of_mul_le_mul_left (by linarith) h0

open Finset in
/-- Scaling the tests by a factor at most one yields the stated upper bound for the objective in terms of the extremizer. -/
theorem IsOppositeFamilyExtremizer.scaled_tests_objective_le_extremizer (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ 1) {η : FrobeniusFamilyFiltration p M} (hη : η.HasFiniteFiltrationDegree) :
    CompletedFamilyFiltration.divisorDegree N (fun v ↦ θ • z v) η ≤ (N.card * θ - 2) * conePairing w η := by
  have hle := (projective_limit_is_objective_support p N z).le η hη
  rw [hw.projective_support_eq_smul_extremizer h h2, cone_pairing_smul_right, coe_nat_sub_two_of_two_le h2, cone_pairing_comm] at hle
  have hsum := sum_le_sum fun v (statusFlagWeight : v ∈ N) ↦ hw.upperRayWithBot statusFlagWeight (h.norm v statusFlagWeight) h0 hθ η
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [projective_degree_objective_eq] at hle ⊢
  nlinarith

/-- At equality in the opposite-family support bound, rescaling the tests by two divided by the point count gives a support of norm zero. -/
theorem IsEqualNormOppositeFamily.rescale_support_norm_eq_zero_of_sharp (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ radialNorm (complexPlaceFourierKernel p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    radialNorm (complexPlaceFourierKernel p N fun v ↦ θ • z v) = 0 := by
  have H := projective_limit_is_objective_support p N fun v ↦ θ • z v
  have hWitnessQuantitativeBound : CompletedFamilyFiltration.divisorDegree N (fun v ↦ θ • z v) (complexPlaceFourierKernel p N fun v ↦ θ • z v) ≤ 0 := by
    rcases (common_norm_nonneg_of_nonempty h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | hVanishing
    · obtain ⟨w, hw⟩ := h.exists_extremizer_of_support_bound h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.scaled_tests_objective_le_extremizer h (by omega) hpos (θ := θ)
        (by nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [projective_degree_objective_eq, sub_nonpos]
      exact (Finset.sum_nonpos fun v statusFlagWeight ↦ by
        simpa [radial_norm_smul, h.norm v statusFlagWeight, ← hVanishing] using
          local_pairing_le_mul_norm v (θ • z v) (complexPlaceFourierKernel p N fun v ↦ θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at hWitnessQuantitativeBound
  nlinarith [radial_norm_nonneg (complexPlaceFourierKernel p N fun v ↦ θ • z v)]

open CompletedFamilyFiltration Finset in
private theorem IsOppositeFamilyExtremizer.objective_box_tests_ge_of_orthogonal (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ divisorDegree N (fun v ↦ z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, asymptoticJetPairing v (z v ⊞₂ z' v) w :=
    sum_le_sum fun v hv ↦ by
      have hle := (projective_limit_is_objective_support p N z).le (constantLift _ (z' v)) (by simp [HasFiniteFiltrationDegree, extended_degree_const_filtration])
      rw [filtration_objective_const, hw.projective_support_eq_smul_extremizer h (by omega), cone_pairing_smul_right, coe_nat_sub_two_of_two_le (by omega)] at hle
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have : 0 ≤ conePairing (constantLift (IsAdmissibleReindexing.frobeniusAction K p) (z' v)) w := by nlinarith [sum_eq_zero fun a ha ↦ h0 a ha v hv]
      linarith [hw.con v hv, slope_pairing_add_le_box (ξ := w) (s := v) (z := z v) (z' := z' v)]
  rw [sum_const, nsmul_eq_mul] at hsum
  rw [projective_degree_objective_eq, hw.dg]
  linarith

/-- For orthogonal families with extremizers, the squared norm of the convolved support is bounded below by the scaled sum of squared norms. -/
theorem IsOppositeFamilyExtremizer.support_box_norm_sq_ge_of_orthogonal (hw : IsOppositeFamilyExtremizer N z n w) (hw' : IsOppositeFamilyExtremizer N z' n' w') (h : IsEqualNormOppositeFamily N z n)
    (h' : IsEqualNormOppositeFamily N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ radialNorm (complexPlaceFourierKernel p N fun v ↦ z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.objective_box_tests_ge_of_orthogonal h h3 h0
  have hd' := hw'.objective_box_tests_ge_of_orthogonal (z' := z) h' h3 fun a ha b hb ↦
    (cone_pairing_comm _ _).trans (h0 b hb a ha)
  simp only [cone_box_comm (z' _)] at hd'
  have hsup := CompletedFamilyFiltration.objective_add_le_box N (fun v ↦ z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : conePairing w w' ≤ 0 := by
    have := CompletedFamilyFiltration.inner_le_eval_inner w w' a
    rwa [hw.evaluationFiber ha (h.norm a ha), hw'.evaluationFiber ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : radialNorm (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [radial_norm_sq_box, hw.norm, hw'.norm]
    linarith
  have key := sq_mul_le_support_norm_sq (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [coe_nat_sub_two_of_two_le (by omega)]; linarith)
  rwa [coe_nat_sub_two_of_two_le (by omega)] at key

end Shukta.DigitFiltrations
end
noncomputable section
namespace Shukta.DigitFiltrations
open Filter Topology MetricCone CompleteCAT0Space NNReal Classical
  SubspaceSystem Hom NormalizedCompleteValuedLattice RankedSubspaceSystem
  FiltrationUltralimitTheory IsUltrafilterTight ValuedFiltration EquivariantRankEmbedding

variable {K : Type} [Field K] {G : Type} [Group G]
def CAT0SegmentEquality {I : Type} (𝒰 : Ultrafilter I) {N : I → RankedSubspaceSystem.{0} K} (x : ∀ i, (N i).F) :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncateRange A) ≤ ε
/-- Records the subspace classes and filtration limits of a system family along an ultrafilter, with their compatibility laws. -/
structure RankedSystemUltralimit {I : Type} (𝒰 : Ultrafilter I) (N : I → RankedSubspaceSystem.{0} K) (Ω : RankedSubspaceSystem.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  ultraproduct_class_inf : ∀ ι [Fintype ι] S T, cls ι (fun i ↦ S i ⊓ T i) = cls ι S ⊓ cls ι T
  ultraproduct_class_sup : ∀ ι [Fintype ι] S T, cls ι (fun i ↦ S i ⊔ T i) = cls ι S ⊔ cls ι T
  ultraproduct_class_matrix_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i ↦ (S i).map t) = (cls ι S).map t
  ultraproduct_class_matrix_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i ↦ (S i).pullbackTensorValuation t) = (cls κ S).pullbackTensorValuation t
  cls_top_eq_top : ∀ ι [Fintype ι], cls ι (fun _ ↦ ⊤) = ⊤
  ultraproduct_class_rank : ∀ ι [Fintype ι] S, RankedSubspaceSystem.subspaceRank (cls ι S) = realUltralimit 𝒰 fun i ↦ RankedSubspaceSystem.subspaceRank (S i)
  lim : (∀ i, (N i).F) → Ω.F
  filtration_ultralimit_step_eq : ∀ x, CAT0SegmentEquality 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i ↦ (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → RankedSubspaceSystem.{0} K} {M Ω Ω' : RankedSubspaceSystem.{0} K}
/-- Every family of unit ambient rank systems admits a ranked-system ultralimit. -/
theorem exists_ranked_system_ultralimit 𝒰 (N : I → RankedSubspaceSystem.{0} K) (h : ∀ i, (N i).totalValuation = 1) :
    ∃ Ω, Nonempty (RankedSystemUltralimit 𝒰 N Ω) := by
  rcases ultralimit_order_map_compat 𝒰 N 1 (by simp [h]) with ⟨Ω, ⟨V⟩⟩
  exact ⟨Ω, @V.inducedValuation, @V.surjective_quotient_projection,
    @V.ultraproduct_class_inf, @V.ultraproduct_class_sup,
    V.ultraproduct_class_matrix_map, V.ultraproduct_class_matrix_comap,
    @V.cls_top_eq_top, @V.ultraproduct_class_rank, V.filtrationUltralimit,
    @(V.subspaceLatticeUltraproduct Unit).filtration_ultralimit_step_eq⟩
namespace RankedSystemUltralimit
open RankPreservingSubspaceMorphism
variable (U : RankedSystemUltralimit 𝒰 N Ω) (h : ∀ i, (N i).totalValuation = 1)
theorem cls_bot_eq_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ ↦ ⊥) = ⊥ := by
  simpa using U.ultraproduct_class_matrix_map (0 : Matrix ι ι K) ⊤
include h in
/-- The given class and limit operations agree with a ranked-system ultralimit realization on subspaces and tight filtration families. -/
theorem exists_ultralimit_realization : ∃ V : RankedSubspaceSystem.LatticeUltralimit 𝒰 N Ω, (∀ ι [Fintype ι] S, V.inducedValuation S = U.cls ι S) ∧
    ∀ x, CAT0SegmentEquality 𝒰 x → V.filtrationUltralimit x = U.lim x := by
  choose p hp using exists_product_system_projection (N := fun i ↦ (N i).toSubspaceSystem)
  refine' ⟨⟨⟨fun ι _ ↦ ⟨⟨⟨fun A ↦ U.cls ι fun i ↦ (p i).app ι A, _⟩, _⟩, _, _⟩, _, _⟩,
    fun ι _ ↦ (U.surj ι).forall.2 fun S ↦ ⟨assembleSubspaces S, _⟩,
    fun ι _ S A hA ↦ _, 1, by simp [h]⟩, _, fun x hx ↦ _⟩
  rotate_right 3
  obtain rfl : A = assembleSubspaces S := Sub.ext (by simp [hA, mem_assembled_subspaces_iff])
  rotate_left 2
  ext
  rw [LatticeUltralimit.filtration_ultralimit_step_eq _ hx, U.filtration_ultralimit_step_eq x hx]
  all_goals
    intros
    simp [hp, LatticeUltralimit.inducedValuation, ultraproduct_class_rank,
      ultraproduct_class_sup, ultraproduct_class_inf, cls_top_eq_top, cls_bot_eq_bot,
      app_map_eq, ultraproduct_class_matrix_map,
      app_pullback_eq, ultraproduct_class_matrix_comap]
include U h
theorem totalValuation : Ω.totalValuation = 1 :=
  tendsto_nhds_unique (U.exists_ultralimit_realization h).choose.tendsto_total_valuation_ultralimit
    (by simp [h])
theorem ultralimit_extensionality {x y} (hx : CAT0SegmentEquality 𝒰 x) (hy : CAT0SegmentEquality 𝒰 y) :
    Tendsto (fun i ↦ conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.lim x) (U.lim y))) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  simpa [*] using (V.subspaceLatticeUltraproduct Unit).ultralimit_extensionality hx hy
theorem ultralimit_map_compatibility {x y} (hx : CAT0SegmentEquality 𝒰 x) (hy : CAT0SegmentEquality 𝒰 y) :
    Tendsto (fun i ↦ dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  simpa [*] using (V.subspaceLatticeUltraproduct Unit).ultralimit_map_compatibility hx hy
theorem tendsto_slope_moment_ultralimit {x} (hx : CAT0SegmentEquality 𝒰 x) : Tendsto (fun i ↦ (x i).slopeMoment) 𝒰 (𝓝 (U.lim x).slopeMoment) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  exact e x hx ▸ LatticeUltralimit.tendsto_slope_moment_ultralimit _ hx
theorem filtration_ultralimit_box {x y} (hx : CAT0SegmentEquality 𝒰 x) (hy : CAT0SegmentEquality 𝒰 y) :
    U.lim (fun i ↦ x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  rcases (V.subspaceLatticeUltraproduct Unit).filtration_ultralimit_box hx hy with ⟨ht, E⟩
  simpa [e _ ht, *] using E
theorem filtration_ultralimit_smul (t : ℝ≥0) {x} (hx : CAT0SegmentEquality 𝒰 x) : U.lim (fun i ↦ t • x i) = t • U.lim x := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  rcases (V.subspaceLatticeUltraproduct Unit).filtration_ultralimit_smul hx (tendsto_const_nhds (x := t)) with ⟨hs, E⟩
  simpa [e _ hs, *] using E
theorem filtration_ultralimit_truncate (A : ℝ≥0) {x} (hx : CAT0SegmentEquality 𝒰 x) :
    U.lim (fun i ↦ (x i).truncateRange A) = (U.lim x).truncateRange A := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  rw [← e x hx, ← e _ (tight_of_eventually_bounded_support
    (.of_forall fun _ ↦ bounded_support_truncate_range _ A))]
  exact LatticeUltralimit.filtration_ultralimit_truncate _ hx A
/-- The filtration barycenter commutes with ultralimits under the tightness, law, and sequence hypotheses. -/
theorem ultralimit_comm_filtration_barycenter {x : ℕ → ∀ i, (N i).F} (hx : CAT0SegmentEquality 𝒰 (x 0)) (he : ∀ i, IsSwapInvariantSequence fun n ↦ x n i)
    (hl : ∀ n i, (x n i).slopeMeasure = (x 0 i).slopeMeasure) (hBasisEmbeddingOrPos : IsSwapInvariantSequence fun n ↦ U.lim (x n)) :
    CAT0SegmentEquality 𝒰 (fun i ↦ sequenceCenter fun n ↦ x n i) ∧
      U.lim (fun i ↦ sequenceCenter fun n ↦ x n i) = sequenceCenter fun n ↦ U.lim (x n) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  let W := V.subspaceLatticeUltraproduct Unit
  have lim {z} hz : IsFiltrationUltralimit W z (U.lim z) :=
    e _ hz ▸ ⟨hz, W.filtration_ultralimit_step_eq hz⟩
  have hn n := lim (tight_of_eventually_eq_slope_measure hx (.of_forall (hl n)))
  have hm n : IsFiltrationUltralimit W (fun i ↦ inductiveMean (fun k ↦ x k i) n)
      (inductiveMean (U.lim ∘ x) n) := by
    induction n
    · exact hn 0
    · rename_i n ih
      simp only [inductiveMean, geodesic_interpolate_eq_box _ _ (inv_nat_add_two_mem_unit_interval n)]
      exact (ih.smul tendsto_const_nhds).box ((hn _).smul tendsto_const_nhds)
  rcases ((hn 0).ultralimit_operation_compat.pow 2).isBoundedUnder_le with ⟨B, hB⟩
  have hb n := (eventually_map.1 hB).mono fun i hi ↦
    Real.le_sqrt_of_sq_le (((he i).dist_sq_average_center_le n).trans (div_le_div_of_nonneg_right
      (((he i).dist_sq_to_sequence_center 0).trans_le (le_trans (sub_le_self _ (sq_nonneg _)) hi)) (by positivity)))
  have hr := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  simp [← div_eq_mul_inv] at hr
  have ht :=
    of_approximation_by_tight_families fun ε hε ↦
      (hr.eventually (ge_mem_nhds hε)).exists.elim fun n hn ↦
        ⟨_, (hm n).1, (hb n).mono fun i hi ↦ by
          rw [dist_comm]
          exact hi.trans hn⟩
  exact ⟨ht, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
      le_of_tendsto ((hm n).ultralimit_map_compatibility (lim ht)) (hb n)) hr))
    hBasisEmbeddingOrPos.tendsto_defect_sequence⟩
theorem exists_equivariant_group_action (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, SubspaceSystemAction (Γ i) (N i)) :
    ∃ a : SubspaceSystemAction G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  rcases U.exists_ultralimit_realization h with ⟨V, e, -⟩
  rcases V.exists_equivariant_group_action
    (fun i ↦ { b i with }) with ⟨B, hB⟩
  let π g i : Γ i := if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  refine' ⟨⟨⟨B.hom ∘ π, _, fun g k ι _ ↦ V.surjective_quotient_projection.forall.2 _⟩,
    fun g ↦ B.subspaceRank (π g)⟩, fun g ι _ S T hT ↦ _⟩
  · simp [show π 1 = 1 by
      ext
      simp [π], B.one]
  all_goals
    intros
    simp [← e, hB]
    apply V.cls_eq_of_eventually_eq
  · filter_upwards [hΓ g, hΓ k] with i hg hk
    simp [π, hg, hk, mul_mem hg hk, ← (b i).mul]
  · filter_upwards [hT] with i ⟨hg, ht⟩
    simp [π, hg, ht]
theorem exists_ultraproduct_morphism (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, RankPreservingSubspaceMorphism M (N i)) :
    ∃ D : RankPreservingSubspaceMorphism M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).gradedTarget ι S) → D.gradedTarget ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).actOnFiltration2 x) →
        CAT0SegmentEquality 𝒰 y ∧ D.actOnFiltration2 x = U.lim y := by
  rcases U.exists_ultralimit_realization h with ⟨V, e, -⟩
  refine' ⟨⟨fun ι _ ↦ ⟨fun A ↦ V.inducedValuation fun i ↦ if hi : i ∈ s then (d i hi).gradedTarget ι A else ⊥,
    _⟩, _, _, _, _, _⟩, _, fun x y hy ↦ _⟩
  unfold Monotone
  rotate_right
  have ht := tight_of_eventually_fixed_slope_measure
    (mem_of_superset hs fun i hi ↦ hy i hi ▸ rank_morphism_filtration_distribution _ x)
  refine' ⟨ht, _⟩
  ext : 2
  rw [left, U.filtration_ultralimit_step_eq _ ht]
  apply biInf_congr
  all_goals
    intros
    simp only [← inf_eq_left, DFunLike.coe, filtration_action_step2, ← V.ultraproduct_class_inf,
      ← V.ultraproduct_class_matrix_map, ← V.ultraproduct_class_matrix_comap,
      ← V.ultraproduct_class_direct_sum, ← V.cls_top_eq_top, ← e, V.ultraproduct_class_rank]
    first | apply V.cls_eq_of_eventually_eq | apply real_ultralimit_eq_of_tendsto ∘ tendsto_const_nhds.congr'
    filter_upwards [hs]
    intros
    simp [inf_eq_left, image_direct_sum_eq, image_top_eq_top, preserves_subspace_rank, map_le, le_comap, *]
  gcongr
theorem exists_rank_preserving_hom (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubspaceSystem.Hom (N i).toSubspaceSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N i) ((φ i hi).app ι S) = RankedSubspaceSystem.subspaceRank S) :
    ∃ Φ : M.toSubspaceSystem.Hom Ω.toSubspaceSystem, ∀ ι [Fintype ι] (S : M.Sub ι),
      subspaceRank (M := Ω) (Φ.app ι S) = subspaceRank S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  rcases U.exists_ultralimit_realization h with ⟨V, e, -⟩
  refine' ⟨⟨fun ι _ ↦ ⟨⟨⟨fun A ↦ V.inducedValuation fun i ↦ if hi : i ∈ s then (φ i hi).app ι A else ⊥,
    _⟩, _⟩, _, _⟩, _, _⟩, _⟩
  rotate_right
  intros
  constructor
  all_goals
    intros
    simp [← V.ultraproduct_class_sup, ← V.ultraproduct_class_inf, ← V.cls_top_eq_top,
      ← V.cls_bot_eq_bot, ← V.ultraproduct_class_matrix_map, ← V.ultraproduct_class_matrix_comap,
      ← e, V.ultraproduct_class_rank]
    first | apply V.cls_eq_of_eventually_eq | apply real_ultralimit_eq_of_tendsto ∘ tendsto_const_nhds.congr'
    filter_upwards [hs]
    intros
    simp [app_map_eq, app_pullback_eq, *]
/-- Pointwise reductions induce a reduction between ultralimits that commutes with the classes and with limits of tight filtration families. -/
theorem exists_reduction_between_ultralimits (U' : RankedSystemUltralimit 𝒰 N' Ω') (d : ∀ i, RankPreservingSubspaceMorphism (N i) (N' i)) :
    ∃ D : RankPreservingSubspaceMorphism Ω Ω',
      (∀ ι [Fintype ι] S, D.gradedTarget ι (U.cls ι S) = U'.cls ι fun i ↦ (d i).gradedTarget ι (S i)) ∧
      ∀ x, CAT0SegmentEquality 𝒰 x → D.actOnFiltration2 (U.lim x) = U'.lim fun i ↦ (d i).actOnFiltration2 (x i) := by
  rcases U.exists_ultralimit_realization h with ⟨V, c, l⟩
  rcases U'.exists_ultralimit_realization (fun i ↦ (d i).totalValuation.trans (h i)) with ⟨W, c', l'⟩
  rcases V.exists_ultraproduct_morphism W d with ⟨D, hd⟩
  refine' ⟨D, by simp [← c, ← c', hd], fun x hx ↦ _⟩
  rw [← l _ hx]
  exact (V.morphism_ultraproduct_filtration W d hd hx).trans (l' _ <|
    tight_of_eventually_eq_slope_measure hx
    (.of_forall fun i ↦ rank_morphism_filtration_distribution _ _))
end RankedSystemUltralimit
theorem CAT0SegmentEquality.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).totalValuation = 1) (hx : CAT0SegmentEquality 𝒰 x)
    (hy : CAT0SegmentEquality 𝒰 y) :
    CAT0SegmentEquality 𝒰 fun i ↦ x i ⊞₂ y i := IsUltrafilterTight.box hx hy
theorem CAT0SegmentEquality.const (x : M.F) : CAT0SegmentEquality 𝒰 (N := fun _ ↦ M) fun _ ↦ x :=
  tight_of_eventually_fixed_slope_measure EventuallyEq.rfl
theorem CAT0SegmentEquality.tight_of_eventually_eq_slope_measure {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : CAT0SegmentEquality 𝒰 x)
    (h : ∀ i, (y i).slopeMeasure = (x i).slopeMeasure) :
    CAT0SegmentEquality 𝒰 y := FiltrationUltralimitTheory.IsUltrafilterTight.tight_of_eventually_eq_slope_measure hx (.of_forall h)

/-- An equivariant extension realized by compatible ultralimits of the source and target systems. -/
structure UltralimitExtension (𝒰 : Ultrafilter I) (S T : EquivariantRankArrow K G) extends Ext S T where
  U : RankedSystemUltralimit 𝒰 (fun _ ↦ S.src.M) T.src.M
  U' : RankedSystemUltralimit 𝒰 (fun _ ↦ S.tgt.M) T.tgt.M
  source_embedding_eq_class : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ ↦ A
  target_embedding_eq_class : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ ↦ A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n ↦ (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n ↦ (S.tgt.a.hom g).app ι (A n)
  gradedTarget : ∀ ι [Fintype ι] A, T.d.gradedTarget ι (U.cls ι A) = U'.cls ι fun n ↦ S.d.gradedTarget ι (A n)
/-- Every equivariant reduction system admits an ultralimit extension. -/
theorem exists_ultralimit_extension (𝒰 : Ultrafilter I) (S : EquivariantRankArrow K G) : ∃ T, Nonempty (UltralimitExtension 𝒰 S T) := by
  have one (O : EquivariantRankedObject K G) (_ : I) := O.one
  choose Ω u using fun O ↦ exists_ranked_system_ultralimit 𝒰 _ (one O)
  let U O := (u O).some
  choose a ha using fun O ↦ (U O).exists_equivariant_group_action (one O)
    ⊤ (by simp) fun _ ↦ O.a.comp (Subgroup.subtype ⊤)
  choose Φ hf he using fun O ↦ (U O).exists_rank_preserving_hom (one O)
    _ univ_mem (fun _ _ ↦ .identityHom _) (by simp)
  simp [← funext_iff (α := I), SubspaceSystemAction.comp] at he ha
  have hb O g ι [Fintype ι] A := (ha O g ι A _ EventuallyEq.rfl).symm
  let P O := EquivariantRankedObject.mk _ (a O) ((U O).totalValuation (one O))
  let i O : EquivariantRankEmbedding O.a (a O) := ⟨Φ O, hf O, by simp [he, hb]⟩
  rcases S with ⟨X, Y, d⟩
  rcases (U X).exists_reduction_between_ultralimits (one X) (U Y)
    (fun _ ↦ d.toRankPreservingSubspaceMorphism) with ⟨D, hd, -⟩
  refine' ⟨⟨P X, P Y, D, fun g ι _ ↦ ((U X).surj ι).forall.2 _⟩,
    ⟨⟨i _, i _, _⟩, U _, U _, he _, he _, hb _, hb _, hd⟩⟩
  · simp [P, hb, hd, d.commutes_with_action]
  · intros
    ext
    simp [actOnFiltration2, EquivariantRankMorphism.actOnFiltration2, i, he, hd]
namespace UltralimitExtension
variable {S T : EquivariantRankArrow K G} (E : UltralimitExtension 𝒰 S T)
theorem source_embedding_eq_ultralimit (x) : E.i.actOnFiltration2 x = E.U.lim fun _ ↦ x := by
  ext
  rw [left, E.U.filtration_ultralimit_step_eq _ (.const x)]
  simp [actOnFiltration2, E.source_embedding_eq_class]
theorem target_embedding_eq_ultralimit (x) : E.i'.actOnFiltration2 x = E.U'.lim fun _ ↦ x := by
  ext
  rw [left, E.U'.filtration_ultralimit_step_eq _ (.const x)]
  simp [actOnFiltration2, E.target_embedding_eq_class]
theorem action_ultraproduct_filtration (g) {x} (hx : CAT0SegmentEquality 𝒰 x) :
    T.src.a.actOnFiltration2 g (E.U.lim x) = E.U.lim fun n ↦ S.src.a.actOnFiltration2 g (x n) := by
  ext
  simp [SubspaceSystemAction.actOnFiltration2, E.U.filtration_ultralimit_step_eq _ hx,
    E.U.filtration_ultralimit_step_eq _ (hx.tight_of_eventually_eq_slope_measure fun _ ↦
      map_filtration_slope_measure _ _ _),
    IsRankPreservingHom.rank_preserving_hom_app_iInf (T.src.a.subspaceRank g), E.act]
theorem reduction_comm_ultralimit {x} (hx : CAT0SegmentEquality 𝒰 x) : T.d.actOnFiltration2 (E.U.lim x) = E.U'.lim fun n ↦ S.d.actOnFiltration2 (x n) := by
  rcases E.U.exists_reduction_between_ultralimits (fun _ ↦ S.src.one) E.U'
    (fun _ ↦ S.d.toRankPreservingSubspaceMorphism) with ⟨D, hd, hl⟩
  refine .trans ?_ (hl x hx)
  ext t
  rcases E.U.surj Unit ((E.U.lim x).step t) with ⟨A, ha⟩
  simp [EquivariantRankMorphism.actOnFiltration2, ← ha, E.gradedTarget, hd]
end UltralimitExtension

end Shukta.DigitFiltrations
end
end
end
end
