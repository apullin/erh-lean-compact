module

public import TensorValuation.Spectral.LogarithmicValuation
public import TensorValuation.Spectral.ConstrainedSpectralPoints
public import TensorValuation.Graph.IntegralRestrictions
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import Valuation.Dyadic.LaurentEncoding

/-! Extends tensor valuations under weighted pullback bounds and characterizes asymptotic approximate restriction using realizing valuations and four-point comparisons. -/

section
@[expose] public section

open Finset Filter Topology

namespace Shukta.TensorValuationExtension

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def slopeMoment (F : TensorValuation P) (w : Ω → ℝ) (σ : Ω → Z → P) x :=
  ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x

variable (F : TensorValuation P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem weighted_pullback_nonneg (hw : ∀ ω, 0 ≤ w ω) (x : HasInjectiveSlotPlacement (P ⊕ Z)) : 0 ≤ slopeMoment F w σ x :=
  sum_nonneg fun ω _ ↦ mul_nonneg (hw ω) (TensorValuation.entropyProfile_nonneg _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem weighted_pullback_push (x : HasInjectiveSlotPlacement (P ⊕ Z)) : slopeMoment F w σ (placeTensor (push x.y x.T) id) = slopeMoment F w σ x := by
  simp only [slopeMoment, TensorValuation.push']; rfl

theorem weighted_pullback_tensor_mul {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    slopeMoment F w σ (placeTensor (tensorProductLocalFactorization S T) id) = slopeMoment F w σ (placeTensor S id) + slopeMoment F w σ (placeTensor T id) := by
  simp only [slopeMoment, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ ↦ by rw [TensorValuation.mul _ S T id hS hT]

theorem weighted_pullback_one : slopeMoment F w σ (placeTensor (fun _ : P ⊕ Z → Unit ↦ 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit ↦ (1 : ℚ)) = equalityTensor (A := Unit) univ :=
    funext fun z ↦ by simp [equalityTensor]
  simp [slopeMoment, this, TensorValuation.toActionUnit]

open LiftedFiltration in
/-- Contracting the additional vertices cannot increase the valuation relative to any placement of those vertices in the original space. -/
theorem val_contraction_le [Inhabited P] {X} [Fintype X] f (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (placeTensor (weightedVertexContraction f W) id) ≤ F.val (placeTensor W (Sum.elim id s)) :=
  (F.val_le_of_weighted_reindex (Sum.elim id s) _ (extendTensorByUnusedVertices Z (weightedVertexContraction f W)) (fun _ _ ↦ 1) (fun _ x ↦ x)
    (fun z ↦ by simp [extendTensorByUnusedVertices]) id).trans (F.transportData (embed_contract_restricts f W) _)

/-- Pairs tensors with positive upper bounds for the exponential of their normalized weighted pullback values. -/
def weightedPullbackBounds (w : Ω → ℝ) (G : ℝ) : Set (TensorRestrictionTheory.FiniteAlphabetTensor ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (slopeMoment F w σ (placeTensor b.1.f id) / G) ≤ b.2)}

open Real TensorRestrictionTheory LiftedFiltration in
/-- Normalized nonnegative weights make the exponential bounds from weighted pullbacks an admissible family. -/
theorem admissible_weighted_pullback_bounds [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    IsAdmissibleWeightFamily (F.expValuation id G) (weightedPullbackBounds F σ w G) where
  one := ⟨one_pos, fun _ ↦ by
    show exp (slopeMoment F w σ (placeTensor (fun _ : P ⊕ Z → Unit ↦ (1 : ℚ)) id) / G) ≤ 1
    rw [weighted_pullback_one, zero_div, exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h ↦ ?_⟩
    change tensorProductLocalFactorization a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e ↦ h (funext fun z ↦ by simp [tensorProductLocalFactorization, e])
    have h2 : b.1.f ≠ 0 := fun e ↦ h (funext fun z ↦ by simp [tensorProductLocalFactorization, e])
    change exp (slopeMoment F w σ (placeTensor (tensorProductLocalFactorization a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [weighted_pullback_tensor_mul F σ h1 h2, add_div, exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold TensorValuation.expValuation
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e ↦ h0 (funext fun x ↦ by simp [weightedVertexContraction, e])
    refine le_trans (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (placeTensor (weightedVertexContraction f b.1.f) id) = ∑ ω, w ω * F.val (placeTensor (weightedVertexContraction f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ slopeMoment F w σ (placeTensor b.1.f id) :=
          sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (val_contraction_le F f b.1.f (σ ω)) (hw ω)

open Real in
omit [Fintype Z] [DecidableEq Z] in
theorem mul_log_exp_valuation {G} (hG : 0 < G) x :
    G * log (F.expValuation id G (TensorRestrictionTheory.ofFiniteTensor (push x.y x.T))) = F.val x := by
  have e : F.val (placeTensor (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold TensorValuation.expValuation
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [log_zero, mul_zero, ← e, h, F.zero]
  · rw [log_exp, mul_div_cancel₀ _ hG.ne']; exact e

open Real in
/-- A finite tensor valuation extends to the enlarged point set below the weighted average of its pullbacks. -/
theorem exists_dominated_extension_finite [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.triple_valuation_exponent_nonneg (id : P → P)]⟩
  obtain ⟨φ, h', hb, hSpectrumExtends⟩ := (admissible_weighted_pullback_bounds F σ hw hw1 hs).exists_constrained_spectral_point (F.is_spectral_point_exp_val id hg hs)
  obtain ⟨H, hH⟩ := TensorValuation.exists_valuation_log_spectrum h'
  refine ⟨H.scaleFiltration s hs.le, TensorValuation.ext (funext fun x ↦ ?_), fun x ↦ ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r ↦ s * log r) (hSpectrumExtends (TensorRestrictionTheory.ofFiniteTensor (push x.y x.T)))).trans
      (mul_log_exp_valuation F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z ↦ by simp [push, hT]
    rw [this, h'.zero, log_zero, mul_zero]
    exact weighted_pullback_nonneg F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_tensor_ne_zero hT x.y)
  have h1 := h'.one_le_of_nonzero_evaluation _ t ht
  have := hb (TensorRestrictionTheory.ofFiniteTensor (push x.y x.T), exp (slopeMoment F w σ x / s))
    ⟨exp_pos _, fun _ ↦ (congrArg (fun m ↦ exp (m / s)) (weighted_pullback_push F σ x)).le⟩
  rw [← le_div_iff₀' hs, log_le_iff_le_exp (by linarith)]
  exact this

end finite

/-- A class of tensor valuations is closed under pullback and admits dominated weighted extensions on finite point sets. -/
structure HasFiniteWeightedExtensions (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : TensorValuation Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.pullbackTensorValuation f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : TensorValuation P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧ G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x

theorem HasFiniteWeightedExtensions.selectedGradedLayers [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : HasFiniteWeightedExtensions w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧
      (∀ x : HasInjectiveSlotPlacement P, (∀ v, .inl (x.y v) ∈ s) → (G.pullbackTensorValuation Sum.inl).val x = F.val x) ∧
      ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ slopeMoment F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p ↦ if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o ↦ o.elim (Classical.arbitrary P) (·.1)) fun q ↦ σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p ↦ .inl (.inl (ρ p)))
    fun z ↦ if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.pullbackTensorValuation ι) (fun ω z ↦ .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.pullbackTensorValuation τ, h𝒞.comap τ hG, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (congrArg (fun K : TensorValuation _ ↦ K.val {x with y := fun v ↦ .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y ↦ F.val {x with y := y}) (funext fun v ↦ ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ ↦
    congrArg (w ω * ·) (congrArg (fun y ↦ F.val {x with y := y}) (funext fun v ↦ ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem eventually_contains_placement {Q} (x : HasInjectiveSlotPlacement Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v ↦
    hs (mem_image_of_mem _ (mem_univ v))

/-- Finite weighted extensions yield a global dominated extension preserving approximation properties common to the valuation class. -/
theorem HasFiniteWeightedExtensions.exists_extension_of_finite_extensions [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : HasFiniteWeightedExtensions w 𝒞)
    (hmem : 𝒞 F) : ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.dist_bound_of_difference_entropy O) → G.dist_bound_of_difference_entropy O) ∧
      G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  choose finiteExtensions hC hA hB using h𝒞.selectedGradedLayers F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have hEventuallyLocal : ∀ x : HasInjectiveSlotPlacement (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x ↦ Ultrafilter.of_le _ (eventually_contains_placement x)
  obtain ⟨G, hG, hMod⟩ := TensorValuation.exists_ultralimit_of_bounded_dist 𝒰 finiteExtensions fun p q ↦
    ⟨_, (hEventuallyLocal (placeTensor (equalityTensor (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs ↦
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO ↦ hMod O (.of_forall fun i ↦ hO _ (hC i)), TensorValuation.ext (funext fun x ↦ ?_),
    fun x ↦ le_of_tendsto (hG x) ((hEventuallyLocal x).mono fun s hs ↦ hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((hEventuallyLocal {x with y := Sum.inl ∘ x.y}).mono fun s hs ↦
      (hA s x hs).symm))

/-- Every tensor valuation on a nonempty base extends below a prescribed convex combination of pullbacks. -/
theorem exists_dominated_extension_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x :=
  let ⟨G, _, h⟩ := HasFiniteWeightedExtensions.exists_extension_of_finite_extensions (𝒞 := fun _ ↦ True) F σ
    ⟨fun _ _ ↦ trivial, fun F σ _ ↦ (exists_dominated_extension_finite F σ hw hw1).imp fun _ h ↦ ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

/-- An empty-base valuation admits a dominated extension preserving every approximation monotonicity property. -/
theorem exists_realizing_extension_empty_base [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : TensorValuation (P ⊕ Z),
    (∀ O, F.dist_bound_of_difference_entropy O → G.dist_bound_of_difference_entropy O) ∧ G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  obtain ⟨samplePoint, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.pullbackTensorValuation f).val x = (F.pullbackTensorValuation g).val x :=
    fun f g x ↦ congrArg (fun y ↦ F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.pullbackTensorValuation (Sum.elim id (σ samplePoint)), fun O h ↦ h.pullbackTensorValuation _,
    TensorValuation.ext (funext fun x ↦ congrArg (fun y ↦ F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x ↦ ?_⟩
  rw [slopeMoment, ← one_mul ((F.pullbackTensorValuation _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ ↦ congrArg (w ω * ·) (key _ _ x)).le

theorem exists_extension_empty_base [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x :=
  (exists_realizing_extension_empty_base F σ hw1).imp fun _ h ↦ h.2

end Shukta.TensorValuationExtension
open Finset

namespace Shukta.OrderDual

open TensorRestrictionTheory (Cone FiniteAlphabetTensor ofFiniteTensor IsTensorValuation CoordinateSubspace tensor_valuations_form_cone)

/-- A sequence of cone elements satisfying the shift inequality yields a normalized cone element satisfying the corresponding stationary inequality. -/
theorem exists_normalized_cone_witness {M} [Mul M] [One M] {c : M → ℝ} {C}
    (hC : Cone c C) S T {l}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.filtrationUltralimit (Set.range fun W ↦ (l, T * W, 1, S * W))
    (fun r ↦ r.1 * p 0 r.2.1) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos := fun m U ↦ (hC.pointwise_bound _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) ↦ h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have idempotent_sub_one_mem_prime_pow : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.joinVal p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) ↦ step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left idempotent_sub_one_mem_prime_pow (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W ↦ by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : ThresholdClass}

noncomputable def ν (O : ThresholdClass) (B : (∀ v, Y v) → ℚ) (U : FiniteAlphabetTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem nu_le_of_approx {U : FiniteAlphabetTensor ℚ V} {J : ℕ} (h : IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

/-- The minimal diagonal overhead is attained by an approximation with a natural number of labels. -/
theorem exists_approx_attaining_nu (hB : Integral B) (h0 : B ≠ 0) (U : FiniteAlphabetTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | IsAsymptoticApproxRestriction O U.f (tensorProductLocalFactorization (equalityTensor (A := Fin J) univ) B)})
    ⟨_, IsAsymptoticApproxRestriction.of_tensor_restriction ((equality_tensor_integral _).tensorProductLocalFactorization hB) (TensorValuationExtension.HasDiagonalRestriction.card U.f h0)⟩⟩

/-- The minimal diagonal overhead defines a monotone subadditive functional for a nonzero integral target. -/
theorem nu_is_subadditive_monotone (hB : Integral B) (h0 : B ≠ 0) : IsTensorValuation (ν O B) where
  mono S T h := by
    obtain ⟨J, shift_scale_tendsto_atTop, h'⟩ := exists_approx_attaining_nu (O := O) hB h0 T
    rw [shift_scale_tendsto_atTop]
    exact nu_le_of_approx (IsAsymptoticApproxRestriction.of_restriction_left ((equality_tensor_integral _).tensorProductLocalFactorization hB) h h')
  add X _ F G := by
    obtain ⟨J, shift_scale_tendsto_atTop, h⟩ := exists_approx_attaining_nu (O := O) hB h0 (ofFiniteTensor F)
    obtain ⟨J', hJ', h'⟩ := exists_approx_attaining_nu (O := O) hB h0 (ofFiniteTensor G)
    have := nu_le_of_approx (U := ofFiniteTensor (F + G)) (add_approx_restrictions hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using nu_le_of_approx (U := ofFiniteTensor 0) (J := 0)
          (IsAsymptoticApproxRestriction.of_tensor_restriction ((equality_tensor_integral _).tensorProductLocalFactorization hB) (zero_integral_restriction _).transportData))
    (by unfold ν; positivity)

/-- A tensor factor in an approximation can be replaced by an asymptotically approximable tensor when the final target is integral. -/
theorem approx_trans_tensor_factor {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : IsAsymptoticApproxRestriction O S T)
    (h' : IsAsymptoticApproxRestriction O (tensorProductLocalFactorization T U) B) : IsAsymptoticApproxRestriction O (tensorProductLocalFactorization S U) B := by
  obtain ⟨q, hq, hIntegralMultipleU⟩ := exists_pos_nat_smul_integral U
  have hU := SpectralResolution.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact IsAsymptoticApproxRestriction.of_restriction_left hB ((SpectralResolution.reductionChain_refl S).tensorProductLocalFactorization hU)
    ((h.tensorProductLocalFactorization _ hIntegralMultipleU).trans hB (IsAsymptoticApproxRestriction.of_restriction_left hB ((SpectralResolution.reductionChain_refl T).tensorProductLocalFactorization (SpectralResolution.smul _ U)) h'))

/-- Collects the unit-weight tensor comparisons induced by asymptotic approximate restriction. -/
def approximationRelations (O : ThresholdClass) V [Fintype V] [DecidableEq V] :
    Set (ℝ × FiniteAlphabetTensor ℚ V × ℝ × FiniteAlphabetTensor ℚ V) :=
  {r | ∃ S T : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S.f T.f ∧ r = (1, S, 1, T)}

/-- The minimal diagonal overhead respects every approximation relation after multiplication by an arbitrary tensor. -/
theorem nu_mono_for_approx_relations (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ approximationRelations O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, shift_scale_tendsto_atTop, h'⟩ := exists_approx_attaining_nu (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, shift_scale_tendsto_atTop]
  exact nu_le_of_approx (U := S * U) (approx_trans_tensor_factor ((equality_tensor_integral _).tensorProductLocalFactorization hB) h h')

open Fin in
/-- The minimal overhead for the next tensor power is bounded by the preceding overhead after exchanging the extra tensor factor. -/
theorem nu_pow_succ_le {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) m W :
    ν O (approx_tensor_pow (m + 1) T) (ofFiniteTensor (approx_tensor_pow (m + 1) S) * (ofFiniteTensor T * W)) ≤
      ν O (approx_tensor_pow m T) (ofFiniteTensor (approx_tensor_pow m S) * (ofFiniteTensor S * W)) := by
  obtain ⟨J, shift_scale_tendsto_atTop, h⟩ := exists_approx_attaining_nu (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m) (ofFiniteTensor (approx_tensor_pow m S) * (ofFiniteTensor S * W))
  rw [shift_scale_tendsto_atTop]
  refine nu_le_of_approx (IsAsymptoticApproxRestriction.of_restriction_left ((equality_tensor_integral _).tensorProductLocalFactorization (hT.approx_tensor_pow _))
    (SpectralResolution.sub' (S := tensorProductLocalFactorization (approx_tensor_pow (m + 1) S) (tensorProductLocalFactorization T W.f)) (T := tensorProductLocalFactorization (tensorProductLocalFactorization (approx_tensor_pow m S) (tensorProductLocalFactorization S W.f)) T)
      (fun v x ↦ ((tail x.1, x.1 0, x.2.2), x.2.1)) fun x ↦ ?_)
    (IsAsymptoticApproxRestriction.of_restriction_right ((equality_tensor_integral _).tensorProductLocalFactorization (hT.approx_tensor_pow _)) (h.tensorProductLocalFactorization T hT)
      (SpectralResolution.sub' (fun v x ↦ (x.1.1, cons x.2 x.1.2)) fun x ↦ ?_)))
  · simp only [tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, tail]
    ring
  · dsimp [tensorProductLocalFactorization, approx_tensor_pow]
    rw [prod_univ_succ]
    simp only [cons_zero, cons_succ]
    ring

open Real in
theorem exists_constrained_spectral_point {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬IsAsymptoticApproxRestriction O S T) :
    ∃ φ : FiniteAlphabetTensor ℚ V → ℝ, CoordinateSubspace φ ∧ φ (ofFiniteTensor T) < φ (ofFiniteTensor S) ∧
      ∀ S' T' : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (IsAsymptoticApproxRestriction.of_subexponential_block_overhead hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (tensor_valuations_form_cone (K := ℚ) (V := V)).restrictToDigitInterval (approximationRelations O V)
  have hν := fun m ↦ And.intro (nu_is_subadditive_monotone (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m))
    (nu_mono_for_approx_relations (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m))
  obtain ⟨f, hf, f1, hPrimaryStepRepresentation⟩ := exists_normalized_cone_witness hC (ofFiniteTensor S) (ofFiniteTensor T) (exp_pos η).le
    (fun m ↦ exp (-(η * m)) • fun W ↦ ν O (approx_tensor_pow m T) (ofFiniteTensor (approx_tensor_pow m S) * W))
    (fun m ↦ hC.smul _ (hC.tr _ (hν m) _) _ (exp_pos _).le) (fun m ↦ by
      obtain ⟨J, shift_scale_tendsto_atTop, hMinimizingApprox⟩ := exists_approx_attaining_nu (O := O) (hT.approx_tensor_pow (m + 1)) (tensor_power_ne_zero h0 (m + 1))
        (ofFiniteTensor (approx_tensor_pow (m + 1) S))
      have hlt := lt_of_not_ge fun hle ↦ hno (m + 1) J m.succ_pos hle hMinimizingApprox
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), shift_scale_tendsto_atTop, exp_neg]
      rw [inv_mul_eq_div, one_le_div (exp_pos _)]
      exact hlt.le) fun m W ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (nu_pow_succ_le S hT h0 m W) (exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := IsTensorValuation.finiteCoordinateSubmodule hf.1 f1 (insert (exp η, ofFiniteTensor T, 1, ofFiniteTensor S) (approximationRelations O V)) (by
    rintro r (rfl | hr) U
    · simpa using hPrimaryStepRepresentation U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.one_le_of_nonzero_evaluation T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h ↦ by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [add_one_lt_exp hη.ne']

/-- A spectral point monotone under approximation induces a realizing tensor valuation by logarithmic evaluation. -/
theorem exists_realizing_log_valuation {φ : FiniteAlphabetTensor ℚ V → ℝ} (hφ : CoordinateSubspace φ)
    (hIndexedEstimate : ∀ S T : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S.f T.f → φ S ≤ φ T) :
    ∃ F : TensorValuation V, F.dist_bound_of_difference_entropy O ∧ ∀ x : HasInjectiveSlotPlacement V, F.val x = Real.log (φ (ofFiniteTensor (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensorValuation.exists_valuation_log_spectrum hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h ↦ ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.val_eq_zero_of_constant_placement S y isEmptyElim).trans_le (F.val_eq_zero_of_constant_placement T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_tensor_ne_zero hS0 y)
  exact Real.log_le_log (by linarith [hφ.one_le_of_nonzero_evaluation _ t ht]) (hIndexedEstimate _ _ (h.push y))

/-- Comparison under every realizing tensor valuation implies asymptotic approximate restriction to a nonzero integral target. -/
theorem approx_of_all_realizing_valuations {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.dist_bound_of_difference_entropy O → F.val (placeTensor S id) ≤ F.val (placeTensor T id)) : IsAsymptoticApproxRestriction O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, hIndexedEstimate⟩ := exists_constrained_spectral_point (hT.push id) (push_tensor_ne_zero h0 id) fun h' ↦
    hST (IsAsymptoticApproxRestriction.of_restriction_left hT (TensorValuationExtension.restricts_push_id S) (IsAsymptoticApproxRestriction.of_restriction_right hT h' (TensorValuationExtension.push_id_restricts T)))
  obtain ⟨F, hF, rayClassCharacterData⟩ := exists_realizing_log_valuation hφ hIndexedEstimate
  have := h F hF
  rw [rayClassCharacterData, rayClassCharacterData] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_tensor_ne_zero h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.one_le_of_nonzero_evaluation _ t ht]) hlt))

end Shukta.OrderDual
open Finset Filter Topology

namespace Shukta

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : ThresholdClass} [Nonempty V]

theorem IsAsymptoticApproxRestriction.sum_restricts_direct_sum {ι} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, IsAsymptoticApproxRestriction O (S i) (T i)) : IsAsymptoticApproxRestriction O (∑ i, S i) (coordinateProduct T) :=
  OrderDual.approx_sum_from_direct_sum hT h

theorem TensorValuation.dist_bound_of_difference_entropy.le' {P} {F : TensorValuation P} (hF : F.dist_bound_of_difference_entropy O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : IsAsymptoticApproxRestriction O S T) y :
    F.val (placeTensor S y) ≤ F.val (placeTensor T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.entropyProfile_nonneg _
  obtain ⟨q, hq, hI⟩ := exists_pos_nat_smul_integral S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.flat_locus_smul_directions _) hI (smul_ne_zero hq' hS) y

theorem IsAsymptoticApproxRestriction.subexp_of_valuation_bounds {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.dist_bound_of_difference_entropy O → F.val (placeTensor S id) ≤ F.val (placeTensor T id)) : IsAsymptoticApproxRestriction O S T := by
  inhabit V
  exact OrderDual.approx_of_all_realizing_valuations hT h0 h

end Shukta
open Finset

namespace Shukta.FourPointObstruction
open ValuationConstructions

variable {X : Type} {a : X → ℤ} {IsDiscriminantCoprimePrime nextValidityPredicate : (X → ℤ) → Prop} {J J' lo hi acc z b : ℕ}

open Function in
theorem HasDyadicValuationApproximation.small_exceptional_weight_stable {ι : Type} (s : Finset ι) (h0 : IsDiscriminantCoprimePrime 0) (hhi : 0 < hi) (shift_scale_tendsto_atTop : #s ≤ J)
    (t : ι → X → ℤ) (h : ι → ℤ) (E Z : X → ℤ)
    (ht : ∀ j ∈ s, IsDiscriminantCoprimePrime (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi)
    (H : ∀ x, (a x : ℚ) = ∑ j ∈ s, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z) :
    HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J lo hi acc z := by
  let e : s → Fin J := fun i ↦ Fin.castLE shift_scale_tendsto_atTop (s.equivFin i)
  have he : Injective e := (Fin.castLE_injective shift_scale_tendsto_atTop).comp s.equivFin.injective
  refine ⟨extend e (fun i ↦ t i) 0, extend e (fun i ↦ h i) 0, E, Z,
    fun j ↦ ?_, fun x ↦ ?_⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simpa [he.extend_apply] using ht i i.2
    · simp [extend_apply' _ _ _ hj, h0, hhi]
  · obtain ⟨H1, H2, hCombinedCheckCircuit⟩ := H x
    refine ⟨?_, H2, hCombinedCheckCircuit⟩
    rw [H1, ← sum_coe_sort s]
    congr 2
    refine Fintype.sum_of_injective e he _ _ (fun j hj ↦ ?_) (fun i ↦ ?_)
    · simp [extend_apply' _ _ _ hj]
    · simp [he.extend_apply]

private theorem abs_weighted_int_sum_le {ι : Type} [Fintype ι] s (w : ι → ℝ) (t : ι → ℤ)
    {c B} (hc : 0 ≤ c)
    (hw : ∀ j ∈ s, |w j| ≤ c) (hB : ((∑ j, |t j| : ℤ) : ℝ) ≤ B) : |∑ j ∈ s, w j * t j| ≤ c * B := by
  calc |∑ j ∈ s, w j * t j| ≤ ∑ j ∈ s, c * |(t j : ℝ)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw j hj) (abs_nonneg _))
    _ ≤ c * B := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ ↦ abs_nonneg _).trans ?_) hc
        exact_mod_cast hB

private theorem split_dyadic_sum_by_exponent (h : Fin J → ℕ) (t : Fin J → ℤ) lo hi :
    (2 : ℝ) ^ hi * ∑ j, (t j : ℝ) / 2 ^ h j =
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j +
        2 ^ hi * ∑ j with h j = 0, (t j : ℝ) +
        ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j := by
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  split_ifs <;> first | omega | ring1 | (rw [‹h j = 0›]; ring1)

/-- Truncating a dyadic expansion to the prescribed exponent window controls both the remaining error and the integer carry. -/
private theorem truncated_dyadic_error_and_carry_le {a Z : ℤ} {t : Fin J → ℤ} {h : Fin J → ℕ} (ha : |a| ≤ 2 ^ b)
    (ht : ∑ j, |t j| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (H : |(1 / 2 ^ hi : ℝ) * a - ∑ j, (t j : ℝ) / 2 ^ h j - Z| ≤ 1 / 2 ^ (hi + acc + 1)) :
    |(a : ℝ) - ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j -
      2 ^ hi * (Z + ∑ j with h j = 0, t j : ℤ)| ≤ 1 / 2 ^ acc ∧
      |Z + ∑ j with h j = 0, t j| ≤ 2 ^ z := by
  have split := split_dyadic_sum_by_exponent h t lo hi
  have hp : (0 : ℝ) < 2 ^ hi := by positivity
  have hB : ((∑ j, |t j| : ℤ) : ℝ) ≤ 2 ^ b := by exact_mod_cast ht
  have hS := abs_weighted_int_sum_le (univ.filter fun j ↦ hi + lo < h j)
    (fun j ↦ (2 : ℝ) ^ ((hi : ℤ) - h j)) t (c := 1 / 2 ^ (acc + 1 + b)) (by positivity)
    (fun j hj ↦ by
      rw [abs_of_pos (zpow_pos (by norm_num) _), one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (by have := (mem_filter.1 hj).2; omega)) hB
  rw [show (1 : ℝ) / 2 ^ (acc + 1 + b) * 2 ^ b = 1 / 2 ^ (acc + 1) by field_simp; ring] at hS
  refine (fun hE ↦ ⟨hE, ?_⟩) ?_
  · rw [show (1 : ℝ) / 2 ^ acc = 2 ^ hi * (1 / 2 ^ (hi + acc + 1)) + 1 / 2 ^ (acc + 1) by
      field_simp; ring]
    calc _ = |2 ^ hi * ((1 / 2 ^ hi : ℝ) * a - ∑ j, (t j : ℝ) / 2 ^ h j - Z) +
          ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j| := by
          congr 1; push_cast; linear_combination split - (a : ℝ) * mul_one_div_cancel hp.ne'
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left H hp.le) hS)
  · have hM := abs_weighted_int_sum_le (univ.filter fun j ↦ 0 < h j ∧ h j ≤ hi + lo)
      (fun j ↦ (2 : ℝ) ^ ((hi : ℤ) - h j)) t (c := 2 ^ hi) (by positivity)
      (fun j _ ↦ by
        rw [abs_of_pos (zpow_pos (by norm_num) _), ← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by omega)) hB
    have hP : (1 : ℝ) ≤ 2 ^ hi := one_le_pow₀ one_le_two
    have hQ : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    have hz' : (2 : ℝ) ^ b * 4 ≤ 2 ^ z := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ one_le_two hz
    have e := hE.trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
    suffices hw : |((Z + ∑ j with h j = 0, t j : ℤ) : ℝ)| ≤ 2 ^ z by exact_mod_cast hw
    obtain ⟨e2, hFirstDerivedBound⟩ := abs_le.1 e
    obtain ⟨a2, a3⟩ := abs_le.1 (show |(a : ℝ)| ≤ 2 ^ b by exact_mod_cast ha)
    obtain ⟨hAuxiliaryIdentity, hSummationBound⟩ := abs_le.1 hM
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hQ),
      mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hz')]

/-- A sufficiently accurate real dyadic approximation with bounded terms gives an integer decomposition in the prescribed exponent window. -/
theorem dyadic_window_of_real_approx {X : Type} {a : X → ℤ} {IsDiscriminantCoprimePrime : (X → ℤ) → Prop} (h0 : IsDiscriminantCoprimePrime 0)
    {J J' lo hi acc z b : ℕ}
    (hhi : 0 < hi) (t : Fin J → X → ℤ) (ht : ∀ j, IsDiscriminantCoprimePrime (t j)) (h : Fin J → ℕ) (Z : X → ℤ)
    (hb : ∀ x, |a x| ≤ 2 ^ b ∧ ∑ j, |t j x| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (shift_scale_tendsto_atTop : J ≤ J')
    (H : ∀ x, |(1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x| ≤
      1 / 2 ^ (hi + acc + 1)) :
    HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J' lo hi acc z := by
  obtain ⟨E, hE⟩ : ∃ E : X → ℤ, ∀ x, (E x : ℚ) / 2 ^ lo = a x -
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℚ) ^ ((hi : ℤ) - h j) * t j x -
        2 ^ hi * ((Z x + ∑ j with h j = 0, t j x : ℤ) : ℚ) := by
    refine ⟨fun x ↦ 2 ^ lo * (a x - 2 ^ hi * (Z x + ∑ j with h j = 0, t j x)) -
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, 2 ^ (hi + lo - h j) * t j x, fun x ↦ ?_⟩
    have hs : ∀ j ∈ univ.filter fun j ↦ 0 < h j ∧ h j ≤ hi + lo,
        (2 : ℚ) ^ (hi + lo - h j) * t j x = 2 ^ ((hi : ℤ) - h j) * t j x * 2 ^ lo := fun j hj ↦ by
      rw [mul_right_comm, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      congr 2; have := (mem_filter.1 hj).2; omega
    rw [div_eq_iff (by positivity)]; push_cast; rw [sum_congr rfl hs, ← sum_mul]; ring
  refine HasDyadicValuationApproximation.small_exceptional_weight_stable (univ.filter fun j ↦ 0 < h j ∧ h j ≤ hi + lo) h0 hhi
    ((card_filter_le _ _).trans ((card_fin J).trans_le shift_scale_tendsto_atTop)) t (fun j ↦ (hi : ℤ) - h j) E
    (fun x ↦ Z x + ∑ j with h j = 0, t j x)
    (fun j hj ↦ by have := (mem_filter.1 hj).2; exact ⟨ht j, by omega, by omega⟩) fun x ↦ ?_
  have hSecondWitness := truncated_dyadic_error_and_carry_le (hb x).1 (hb x).2 hlo hz (H x)
  refine ⟨by rw [hE x]; ring, ?_, hSecondWitness.2⟩
  rw [hE x, ← Rat.cast_le (K := ℝ)]
  have := hSecondWitness.1
  push_cast at this ⊢
  exact this

theorem HasDyadicValuationApproximation.regroup_by_exponent {X} {a : X → ℤ} {IsDiscriminantCoprimePrime nextValidityPredicate : (X → ℤ) → Prop} {J lo hi acc z : ℕ}
    (hsum : ∀ (t : Fin J → X → ℤ) (s : Finset (Fin J)), (∀ j, IsDiscriminantCoprimePrime (t j)) → nextValidityPredicate (∑ j ∈ s, t j))
    (h : HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J lo hi acc z) : HasDyadicValuationApproximation a nextValidityPredicate (lo + hi) lo hi acc z := by
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  have hg : ∀ j, (h j + lo).toNat < lo + hi := fun j ↦ by have := (ht j).2; omega
  let g : Fin J → Fin (lo + hi) := fun j ↦ ⟨_, hg j⟩
  refine ⟨fun e ↦ ∑ j with g j = e, t j, fun e ↦ ((e : ℕ) : ℤ) - lo, E, Z,
    fun e ↦ ⟨hsum t _ fun j ↦ (ht j).1, by beta_reduce; omega, by beta_reduce; omega⟩,
    fun x ↦ ?_⟩
  obtain ⟨H1, H2, hCombinedCheckCircuit⟩ := H x
  refine ⟨?_, H2, hCombinedCheckCircuit⟩
  rw [H1]; congr 2
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_apply, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← (mem_filter.1 hj).2]; congr 2
  simp only [g]; have := (ht j).2.1; omega

end Shukta.FourPointObstruction
namespace Shukta.FourPointObstruction.FourCycleContraction

variable {Q X A B : Type}

/-- The indicator tensor enforcing equality across two specified pairs of four vertices. -/
def pairingTensor [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def coordinateCutSide [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => pairingTensor 0 1 2 3
  | false => pairingTensor 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem pairing_tensor_integral (a b c d : Fin 4) : Integral (pairingTensor (Q := Q) a b c d) := fun x ↦ by
  unfold pairingTensor; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

/-- The valuation of a pairing tensor is the sum of the paired distances times the logarithmic alphabet size. -/
theorem val_pairing_tensor_eq [Nonempty Q] (F : TensorValuation (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (placeTensor (pairingTensor (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : IntegrallyEquivalent (pairingTensor (Q := Q) a b c d)
      (tensorProductLocalFactorization (equalityTensor (A := Q) {a, b}) (equalityTensor (A := Q) {c, d})) :=
    ⟨IsIntegralRestriction.sub' (fun _ x ↦ (x, x)) fun x ↦ by grind [pairingTensor, tensorProductLocalFactorization, equalityTensor],
      IsIntegralRestriction.sub' (fun v z ↦ cond (r v) z.1 z.2) fun z ↦ by grind [pairingTensor, tensorProductLocalFactorization, equalityTensor]⟩
  rw [F.congr hE, F.mul _ _ _ (equality_tensor_ne_zero _) (equality_tensor_ne_zero _), F.equality_tensor_pair, F.equality_tensor_pair,
    add_mul]
  rfl

/-- Absence of a realizing four-point violation implies approximate restriction of the crossing pairing to the alternative pairings. -/
theorem approx_crossing_of_no_violation [Nonempty Q] {O : ThresholdClass} (h : ¬ HasFourPointViolation O) :
    IsAsymptoticApproxRestriction O (pairingTensor (Q := Q) 0 2 1 3) (coordinateProduct (coordinateCutSide (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : coordinateCutSide (Q := Q) true ≠ 0 := fun h ↦ by simpa [coordinateCutSide, pairingTensor] using congrFun h fun _ ↦ q
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds (Integral.coordinateProduct fun i ↦ by cases i <;> exact pairing_tensor_integral (Q := Q) _ _ _ _)
    ((IsIntegralRestriction.component_restricts_direct_sum (coordinateCutSide (Q := Q)) true).transportData.target_ne_zero hs) fun F hF ↦ ?_
  have hle := not_lt.1 fun hlt ↦ h ⟨F, hF, hlt⟩
  have log_node_abs_le_sq : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [val_pairing_tensor_eq F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 log_node_abs_le_sq).trans
      ((val_pairing_tensor_eq F ![true, true, false, false] (by decide)).symm.trans_le
        (F.val_le_val_direct_sum coordinateCutSide id true))
  · exact (mul_le_mul_of_nonneg_right h1 log_node_abs_le_sq).trans
      ((val_pairing_tensor_eq F ![true, false, false, true] (by decide)).symm.trans_le
        (F.val_le_val_direct_sum coordinateCutSide id false))

end

/-- Transforming a power of a direct sum expands into a sum indexed by words of summand choices. -/
theorem apply_local_matrices_pow_direct_sum {V ι} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) T :
    applyLocalMatrices A (approx_tensor_pow l (coordinateProduct T)) =
      ∑ ω : Fin l → ι, applyLocalMatrices (fun v x y ↦ A v x fun k ↦ ⟨ω k, y k⟩) (tensorFamilyProd fun k ↦ T (ω k)) := by
  have hAuxiliaryComparison : approx_tensor_pow l (coordinateProduct T) =
      ∑ ω : Fin l → ι, tensorFamilyProd (X := fun _ v ↦ Σ i, W i v) fun k ↦ tensorDirectSummand T (ω k) := by
    funext z
    simp only [approx_tensor_pow, tensorFamilyProd, tensor_direct_sum_eq_sum, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [hAuxiliaryComparison, apply_local_matrices_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [apply_local_matrices_on_support A (fun v (y : ∀ k, W (ω k) v) k ↦ (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy ↦ funext fun k ↦ by simpa using congrFun hy k) fun z hz v ↦ ?_]
  · simp only [tensorFamilyProd, tensor_summand_apply_mk]; rfl
  · rw [tensorFamilyProd, prod_ne_zero_iff] at hz
    choose y hy using fun k ↦ mem_mk_range_of_summand_ne_zero (hz k (mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  pairingTensor 0 1 2 3 (fun v ↦ (z v).1) * pairingTensor 0 3 1 2 fun v ↦ (z v).2

open Fin in
/-- Sign matrix contraction of the ring tensor equals the corresponding explicit four-cycle contraction. -/
theorem apply_sign_ring_eq_cycle_contract [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    applySignMatrices (X := fun _ ↦ X) T ring x = contractTensorWithCovector (fun v x i k ↦ T v x (i, k)) x := by
  rw [applySignMatrices, apply_local_matrices_eq_sum_of_inj _ _ x
    (fun p : A × A × B × B ↦ ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h ↦ ?_) fun y _ hy ↦ ?_]
  · simp [ring, pairingTensor, contractTensorWithCovector, Fintype.sum_prod_type, prod_univ_four, mul_assoc]
  · simp_all [funext_iff, forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, pairingTensor, funext_iff, forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem prod_pairing_tensor_eq {K} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, pairingTensor a b c d (fun v ↦ z v k) = pairingTensor (Q := K → Q) a b c d z := by
  simp [pairingTensor, prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
/-- A product of the two possible pairing tensors agrees with a reindexed four-cycle tensor. -/
theorem prod_pairings_eq_ring_reindex (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    tensorFamilyProd (X := fun _ _ ↦ Q) (fun k ↦ coordinateCutSide (ω k)) z =
      ring fun v ↦ Equiv.piEquivPiSubtypeProd (fun k ↦ ω k = true) (fun _ ↦ Q) (z v) := by
  rw [tensorFamilyProd, ← Fintype.prod_subtype_mul_prod_subtype (fun k ↦ ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← prod_pairing_tensor_eq]
  congr 1 <;> refine prod_congr rfl fun k _ ↦ ?_
  · simp only [k.2, coordinateCutSide]
  · simp only [Bool.eq_false_iff.2 k.2, coordinateCutSide]

open Equiv in
/-- Sign transformations of products of pairing tensors admit cycle terms within the combined alphabet bit budget. -/
theorem exists_cycle_term_of_sign_action (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, IsBoundedCycleTerm (L * l) f ∧ ∀ x,
      applySignMatrices (X := fun _ ↦ X) T (tensorFamilyProd (X := fun _ _ ↦ Q) fun k ↦ coordinateCutSide (ω k)) x = f x := by
  set e := piEquivPiSubtypeProd (fun k ↦ ω k = true) (fun _ : Fin l ↦ Q)
  refine ⟨contractTensorWithCovector fun v x i k ↦ T v x (e.symm (i, k)),
    cycle_term_of_card_bounds _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x ↦ ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k ↦ ω k = true)]
  · rw [← apply_sign_ring_eq_cycle_contract (fun v x w ↦ T v x (e.symm w)) x]
    simp only [applySignMatrices, applyLocalMatrices]
    refine Fintype.sum_equiv (piCongrRight fun _ ↦ e) _ _ fun y ↦ ?_
    simp only [piCongrRight_apply, Pi.map_apply, symm_apply_apply, prod_pairings_eq_ring_reindex] <;> rfl

/-- A dyadic sign approximation of pairing tensor powers yields a four-cycle approximation with controlled bit budget. -/
theorem cycle_approx_of_dyadic_approx (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : HasDyadicSignApprox θ acc J (approx_tensor_pow l (pairingTensor (Q := Q) 0 2 1 3)) (approx_tensor_pow l (coordinateProduct (coordinateCutSide (Q := Q))))) :
    HasCycleApproximation (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) ↦
    exists_cycle_term_of_sign_action (X := Fin l → Q) hQ p.2 fun v x y ↦ A p.1 v x fun k ↦ ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p ↦ hh p.1, Z, by simp, hf, fun x ↦ ?_⟩
  have hS : ((approx_tensor_pow l (pairingTensor (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (endpointFactorization x : ℝ) := by
    rw [approx_tensor_pow, prod_pairing_tensor_eq]
    simp only [pairingTensor, endpointFactorization]; split_ifs <;> simp_all
  have hT : ∀ j, applySignMatrices (A j) (approx_tensor_pow l (coordinateProduct (coordinateCutSide (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j ↦ by
    rw [applySignMatrices, apply_local_matrices_pow_direct_sum, Finset.sum_apply]
    exact sum_congr rfl fun ω _ ↦ hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, sum_div] using hA x

end Shukta.FourPointObstruction.FourCycleContraction
end
end
