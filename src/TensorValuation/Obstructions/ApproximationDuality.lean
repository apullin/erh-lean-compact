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

open TensorRestrictionTheory in
private theorem spectral_one_le_of_ne_zero {V : Type} [Fintype V] [DecidableEq V] [Inhabited V]
    {φ : FiniteAlphabetTensor ℚ V → ℝ} (hφ : CoordinateSubspace φ)
    {U : FiniteAlphabetTensor ℚ V} (hU : U.f ≠ 0) : 1 ≤ φ U := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hU
  cases U
  exact hφ.one_le_of_nonzero_evaluation _ t ht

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
  simp only [slopeMoment, TensorValuation.mul _ S T id hS hT, mul_add, sum_add_distrib]

theorem weighted_pullback_one : slopeMoment F w σ (placeTensor (fun _ : P ⊕ Z → Unit ↦ 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit ↦ (1 : ℚ)) = equalityTensor (A := Unit) univ :=
    funext fun z ↦ by simp [equalityTensor]
  simp [slopeMoment, this, TensorValuation.toActionUnit]

open Real TensorRestrictionTheory LiftedFiltration in
/-- A finite tensor valuation extends to the enlarged point set below the weighted average of its pullbacks. -/
theorem exists_dominated_extension_finite [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  let s := F.g (id : P → P) + 1
  have hs : 0 < s := by dsimp [s]; linarith [F.triple_valuation_exponent_nonneg (id : P → P)]
  let bounds : Set (FiniteAlphabetTensor ℚ (P ⊕ Z) × ℝ) :=
    {b | 0 < b.2 ∧ (b.1.f ≠ 0 → exp (slopeMoment F w σ (placeTensor b.1.f id) / s) ≤ b.2)}
  have hadm : IsAdmissibleWeightFamily (F.expValuation id s) bounds := by
    refine ⟨⟨one_pos, fun _ ↦ ?_⟩, ?_, fun _ hb ↦ hb.1, ?_⟩
    · change exp (slopeMoment F w σ (placeTensor (fun _ : P ⊕ Z → Unit ↦ (1 : ℚ)) id) / s) ≤ 1
      rw [weighted_pullback_one, zero_div, exp_zero]
    · intro a ha b hb
      refine ⟨mul_pos ha.1 hb.1, fun h ↦ ?_⟩
      change tensorProductLocalFactorization a.1.f b.1.f ≠ 0 at h
      have h1 : a.1.f ≠ 0 := fun e ↦ h (funext fun z ↦ by simp [tensorProductLocalFactorization, e])
      have h2 : b.1.f ≠ 0 := fun e ↦ h (funext fun z ↦ by simp [tensorProductLocalFactorization, e])
      change exp (slopeMoment F w σ (placeTensor (tensorProductLocalFactorization _ _) id) / s) ≤ _
      rw [weighted_pullback_tensor_mul F σ h1 h2, add_div, exp_add]
      exact mul_le_mul (ha.2 h1) (hb.2 h2) (exp_pos _).le ha.1.le
    · intro b hb f
      unfold TensorValuation.expValuation
      split_ifs with h0
      · exact hb.1.le
      have hW : b.1.f ≠ 0 := fun e ↦ h0 (funext fun x ↦ by simp [weightedVertexContraction, e])
      refine (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hs.le)).trans (hb.2 hW)
      conv_lhs => rw [← one_mul (F.val _), ← hw1, sum_mul]
      refine sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (hw ω)
      let fω := Sum.elim id (σ ω)
      exact (F.val_le_of_weighted_reindex fω (weightedVertexContraction f b.1.f)
        (extendTensorByUnusedVertices Z (weightedVertexContraction f b.1.f)) (fun _ _ ↦ 1) (fun _ x ↦ x) (fun z ↦ by simp [extendTensorByUnusedVertices, fω]) id).trans
        (F.transportData (embed_contract_restricts f b.1.f) _)
  obtain ⟨φ, hφ, hb, he⟩ := hadm.exists_constrained_spectral_point
    (F.is_spectral_point_exp_val id (le_add_of_nonneg_right zero_le_one) hs)
  obtain ⟨H, hH⟩ := TensorValuation.exists_valuation_log_spectrum hφ
  refine ⟨H.scaleFiltration s hs.le, TensorValuation.ext (funext fun x ↦ ?_), fun x ↦ ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    have e := he (ofFiniteTensor (push x.y x.T))
    refine (congrArg (fun r ↦ s * log r) e).trans ?_
    rw [TensorValuation.expValuation]
    have ep : F.val (placeTensor (push x.y x.T) id) = F.val x := F.push' x.y x.T id
    split_ifs with h
    · change push x.y x.T = 0 at h
      rw [log_zero, mul_zero, ← ep, h, F.zero]
    · rw [log_exp, mul_div_cancel₀ _ hs.ne']
      exact ep
  show s * H.val x ≤ _
  rw [hH]
  by_cases hT : push x.y x.T = 0
  · rw [hT, hφ.zero, log_zero, mul_zero]
    exact weighted_pullback_nonneg F σ hw x
  rw [← le_div_iff₀' hs, log_le_iff_le_exp (zero_lt_one.trans_le (spectral_one_le_of_ne_zero hφ hT))]
  exact hb (ofFiniteTensor (push x.y x.T), exp (slopeMoment F w σ x / s))
    ⟨exp_pos _, fun _ ↦ (congrArg (fun m ↦ exp (m / s)) (weighted_pullback_push F σ x)).le⟩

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

/-- Finite weighted extensions yield a global dominated extension preserving approximation properties common to the valuation class. -/
theorem HasFiniteWeightedExtensions.exists_extension_of_finite_extensions [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : HasFiniteWeightedExtensions w 𝒞)
    (hmem : 𝒞 F) : ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.dist_bound_of_difference_entropy O) → G.dist_bound_of_difference_entropy O) ∧
      G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x := by
  choose finiteExtensions hC hA hB using h𝒞.selectedGradedLayers F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  classical
  have hEventuallyLocal (x : HasInjectiveSlotPlacement (P ⊕ Z)) :
      ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    Ultrafilter.of_le _ ((eventually_ge_atTop (univ.image x.y)).mono fun s hs v ↦
      hs (mem_image_of_mem _ (mem_univ v)))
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
  obtain ⟨ω, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  let f := Sum.elim id (σ ω)
  refine ⟨F.pullbackTensorValuation f, fun _ h ↦ h.pullbackTensorValuation f,
    TensorValuation.ext rfl, fun x ↦ ?_⟩
  have h (i : Ω) : Sum.elim id (σ i) = f := Subsingleton.elim _ _
  simp [slopeMoment, h, ← sum_mul, hw1]

theorem exists_extension_empty_base [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.pullbackTensorValuation Sum.inl = F ∧ ∀ x, G.val x ≤ slopeMoment F w σ x :=
  (exists_realizing_extension_empty_base F σ hw1).imp fun _ h ↦ h.2

end Shukta.TensorValuationExtension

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
      have hScale : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.joinVal p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) ↦ step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left hScale (mul_nonneg hl (hpos 0 (T * W))),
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

/-- Collects the unit-weight tensor comparisons induced by asymptotic approximate restriction. -/
def approximationRelations (O : ThresholdClass) V [Fintype V] [DecidableEq V] :
    Set (ℝ × FiniteAlphabetTensor ℚ V × ℝ × FiniteAlphabetTensor ℚ V) :=
  {r | ∃ S T : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S.f T.f ∧ r = (1, S, 1, T)}

/-- Diagonal overhead defines a tensor valuation respecting every asymptotic approximation relation. -/
theorem nu_is_subadditive_monotone (hB : Integral B) (h0 : B ≠ 0) :
    IsTensorValuation (ν O B) ∧
      ∀ r ∈ approximationRelations O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  have hD (j : ℕ) := (equality_tensor_integral (A := Fin j) (univ : Finset V)).tensorProductLocalFactorization hB
  have attain := exists_approx_attaining_nu (O := O) hB h0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro S T h
    obtain ⟨J, e, hT⟩ := attain T
    rw [e]
    exact nu_le_of_approx (.of_restriction_left (hD J) h hT)
  · intro A _ S T
    obtain ⟨J, eS, hS⟩ := attain (ofFiniteTensor S)
    obtain ⟨K, eT, hT⟩ := attain (ofFiniteTensor T)
    rw [eS, eT, ← Nat.cast_add]
    exact nu_le_of_approx (add_approx_restrictions hB h0 hS hT)
  · intro A _
    refine le_antisymm ?_ (by unfold ν; positivity)
    simpa using nu_le_of_approx (U := ofFiniteTensor (0 : (V → A) → ℚ)) (J := 0)
      (.of_tensor_restriction (hD 0) (zero_integral_restriction _).transportData)
  · rintro _ ⟨S, T, h, rfl⟩ U
    obtain ⟨J, e, hT⟩ := attain (T * U)
    rw [one_mul, one_mul, e]
    obtain ⟨q, hq, hU⟩ := exists_pos_nat_smul_integral U.f
    have hInv := SpectralResolution.smul (q : ℚ)⁻¹ ((q : ℚ) • U.f)
    rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hInv
    refine nu_le_of_approx (U := S * U) (.of_restriction_left (hD J)
      (.tensorProductLocalFactorization (.reductionChain_refl _) hInv) ?_)
    exact (h.tensorProductLocalFactorization _ hU).trans (hD J) (.of_restriction_left (hD J)
      (.tensorProductLocalFactorization (.reductionChain_refl _) (.smul _ U.f)) hT)

open Real Fin in
theorem exists_constrained_spectral_point {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬IsAsymptoticApproxRestriction O S T) :
    ∃ φ : FiniteAlphabetTensor ℚ V → ℝ, CoordinateSubspace φ ∧ φ (ofFiniteTensor T) < φ (ofFiniteTensor S) ∧
      ∀ S' T' : FiniteAlphabetTensor ℚ V, IsAsymptoticApproxRestriction O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (IsAsymptoticApproxRestriction.of_subexponential_block_overhead hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (tensor_valuations_form_cone (K := ℚ) (V := V)).restrictToDigitInterval (approximationRelations O V)
  have hν m := nu_is_subadditive_monotone (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m)
  obtain ⟨f, hf, f1, hshift⟩ := exists_normalized_cone_witness hC (ofFiniteTensor S) (ofFiniteTensor T) (exp_pos η).le
    (fun m ↦ exp (-(η * m)) • fun W ↦ ν O (approx_tensor_pow m T) (ofFiniteTensor (approx_tensor_pow m S) * W))
    (fun m ↦ hC.smul _ (hC.tr _ (hν m) _) _ (exp_pos _).le) (fun m ↦ by
      obtain ⟨J, e, happrox⟩ := exists_approx_attaining_nu (O := O) (hT.approx_tensor_pow (m + 1)) (tensor_power_ne_zero h0 (m + 1))
        (ofFiniteTensor (approx_tensor_pow (m + 1) S))
      have hlt := lt_of_not_ge fun hle ↦ hno (m + 1) J m.succ_pos hle happrox
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), e, exp_neg]
      rw [inv_mul_eq_div, one_le_div (exp_pos _)]
      exact hlt.le) fun m W ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      obtain ⟨J, e, hApprox⟩ := exists_approx_attaining_nu (O := O) (hT.approx_tensor_pow m) (tensor_power_ne_zero h0 m) (ofFiniteTensor (approx_tensor_pow m S) * (ofFiniteTensor S * W))
      rw [e]
      have hI := (equality_tensor_integral (A := Fin J) (univ : Finset V)).tensorProductLocalFactorization
        (hT.approx_tensor_pow (m + 1))
      refine nu_le_of_approx (.of_restriction_left hI ?_ (.of_restriction_right hI (hApprox.tensorProductLocalFactorization T hT) ?_))
      · refine SpectralResolution.sub' (fun _ x ↦ ((tail x.1, x.1 0, x.2.2), x.2.1)) fun x ↦ ?_
        have hf (U W : FiniteAlphabetTensor ℚ V) : (U * W).f = tensorProductLocalFactorization U.f W.f := rfl
        simp only [hf, ofFiniteTensor, tensorProductLocalFactorization, approx_tensor_pow, prod_univ_succ, tail]
        ring
      · refine SpectralResolution.sub' (fun _ x ↦ (x.1.1, cons x.2 x.1.2)) fun x ↦ ?_
        dsimp [tensorProductLocalFactorization, approx_tensor_pow]
        rw [prod_univ_succ]
        simp only [cons_zero, cons_succ]
        ring
  obtain ⟨φ, hφ, hR⟩ := IsTensorValuation.finiteCoordinateSubmodule hf.1 f1 (insert (exp η, ofFiniteTensor T, 1, ofFiniteTensor S) (approximationRelations O V)) (by
    rintro r (rfl | hr) U
    · simpa using hshift U
    · exact hf.2 r hr U)
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := spectral_one_le_of_ne_zero hφ (U := ofFiniteTensor T) h0
  refine ⟨φ, hφ, ?_, fun S' T' h ↦ by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [add_one_lt_exp hη.ne']

end Shukta.OrderDual

namespace Shukta

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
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

open OrderDual TensorRestrictionTheory Real

theorem IsAsymptoticApproxRestriction.subexp_of_valuation_bounds {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.dist_bound_of_difference_entropy O → F.val (placeTensor S id) ≤ F.val (placeTensor T id)) : IsAsymptoticApproxRestriction O S T := by
  inhabit V
  by_contra hST
  obtain ⟨φ, hφ, hlt, hmono⟩ :=
    exists_constrained_spectral_point (hT.push id) (push_tensor_ne_zero h0 id) fun h' ↦
      hST ((h'.of_restriction_right hT (TensorValuationExtension.push_id_restricts T)).of_restriction_left hT
        (TensorValuationExtension.restricts_push_id S))
  obtain ⟨F, hF⟩ := TensorValuation.exists_valuation_log_spectrum hφ
  have hpos {U : FiniteAlphabetTensor ℚ V} (hU : U.f ≠ 0) :=
    zero_lt_one.trans_le (spectral_one_le_of_ne_zero hφ hU)
  have hRealizes : F.dist_bound_of_difference_entropy O := by
    intro W A B _ _ _ _ S T y _ _ hS _ hST
    rcases isEmpty_or_nonempty W with _ | _
    · rw [F.val_eq_zero_of_constant_placement S y isEmptyElim,
        F.val_eq_zero_of_constant_placement T y isEmptyElim]
    rw [hF, hF]
    exact log_le_log (hpos (push_tensor_ne_zero hS y)) (hmono _ _ (hST.push y))
  exact (not_le_of_gt (log_lt_log (hpos (push_tensor_ne_zero h0 id)) hlt))
    (by simpa only [hF] using h F hRealizes)

end Shukta

namespace Shukta.FourPointObstruction
open ValuationConstructions

variable {J : ℕ}

private theorem abs_weighted_int_sum_le {ι : Type} [Fintype ι] (s : Finset ι) (h : ι → ℕ) (t : ι → ℤ)
    {hi b : ℕ} {c : ℤ} (hc : ∀ j ∈ s, hi - (h j : ℤ) ≤ c)
    (ht : ∑ j, |t j| ≤ 2 ^ b) :
    |∑ j ∈ s, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j| ≤ (2 : ℝ) ^ c * 2 ^ b := by
  calc
    _ ≤ ∑ j ∈ s, (2 : ℝ) ^ c * |(t j : ℝ)| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (hc j hj)) (abs_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _).trans
        (by exact_mod_cast ht)

private theorem split_dyadic_sum_by_exponent (h : Fin J → ℕ) (t : Fin J → ℤ) lo hi :
    (2 : ℝ) ^ hi * ∑ j, (t j : ℝ) / 2 ^ h j =
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j +
        2 ^ hi * ∑ j with h j = 0, (t j : ℝ) +
        ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j := by
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  split_ifs <;> first | omega | ring1 | (rw [‹h j = 0›]; ring1)

/-- A sufficiently accurate real dyadic approximation with bounded terms gives an integer decomposition in the prescribed exponent window. -/
theorem dyadic_window_of_real_approx {X : Type} {a : X → ℤ} {IsDiscriminantCoprimePrime : (X → ℤ) → Prop} (h0 : IsDiscriminantCoprimePrime 0)
    {J J' lo hi acc z b : ℕ}
    (hhi : 0 < hi) (t : Fin J → X → ℤ) (ht : ∀ j, IsDiscriminantCoprimePrime (t j)) (h : Fin J → ℕ) (Z : X → ℤ)
    (hb : ∀ x, |a x| ≤ 2 ^ b ∧ ∑ j, |t j x| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (shift_scale_tendsto_atTop : J ≤ J')
    (H : ∀ x, |(1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x| ≤
      1 / 2 ^ (hi + acc + 1)) :
    HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J' lo hi acc z := by
  let s := univ.filter fun j ↦ 0 < h j ∧ h j ≤ hi + lo
  let carry x := Z x + ∑ j with h j = 0, t j x
  let E x := 2 ^ lo * (a x - 2 ^ hi * carry x) - ∑ j ∈ s, 2 ^ (hi + lo - h j) * t j x
  let e : s → Fin J' := Fin.castLE shift_scale_tendsto_atTop ∘ Subtype.val
  have he : Function.Injective e := (Fin.castLE_injective _).comp Subtype.val_injective
  let data := Function.extend e (fun j ↦ (t j, (hi : ℤ) - h j)) (fun _ ↦ (0, 0))
  refine ⟨fun j ↦ (data j).1, fun j ↦ (data j).2, E, carry, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have hi' := (mem_filter.1 i.2).2
      simpa [data, he.extend_apply] using And.intro (ht i) (show -(lo : ℤ) ≤ hi - (h i : ℤ) ∧ hi - (h i : ℤ) < hi by omega)
    · simp [data, Function.extend_apply' _ _ _ hj, h0, hhi]
  intro x
  let M := ∑ j ∈ s, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j x
  have hE : (E x : ℝ) / 2 ^ lo = a x - M - 2 ^ hi * (carry x : ℝ) := by
    have hs : ∀ j ∈ s, (2 : ℝ) ^ (hi + lo - h j) * t j x =
        2 ^ ((hi : ℤ) - h j) * t j x * 2 ^ lo := fun j hj ↦ by
      rw [mul_right_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2
      have := (mem_filter.1 hj).2
      omega
    rw [div_eq_iff (by positivity)]
    push_cast [E]
    rw [sum_congr rfl hs, ← sum_mul]
    dsimp only [M]
    ring
  have hp : (0 : ℝ) < 2 ^ hi := by positivity
  have hS := abs_weighted_int_sum_le (univ.filter fun j ↦ hi + lo < h j) h (fun j ↦ t j x)
    (hi := hi) (c := -(↑(acc + 1 + b) : ℤ)) (fun j hj ↦ by have := (mem_filter.1 hj).2; omega) (hb x).2
  rw [zpow_neg, zpow_natCast, ← one_div,
    show (1 : ℝ) / 2 ^ (acc + 1 + b) * 2 ^ b = 1 / 2 ^ (acc + 1) by field_simp; ring] at hS
  have hErr : |(E x : ℝ) / 2 ^ lo| ≤ 1 / 2 ^ acc := by
    rw [hE, show (1 : ℝ) / 2 ^ acc = 2 ^ hi * (1 / 2 ^ (hi + acc + 1)) + 1 / 2 ^ (acc + 1) by
      field_simp; ring]
    calc _ = |2 ^ hi * ((1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x) +
          ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j x| := by
          congr 1
          dsimp [M, carry]
          push_cast
          linear_combination split_dyadic_sum_by_exponent h (fun j ↦ t j x) lo hi -
            (a x : ℝ) * mul_one_div_cancel hp.ne'
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (H x) hp.le) hS)
  refine ⟨?_, ?_, ?_⟩
  · apply Rat.cast_injective (α := ℝ)
    push_cast
    calc
      (a x : ℝ) = M + (E x : ℝ) / 2 ^ lo + 2 ^ hi * (carry x : ℝ) := by linear_combination -hE
      _ = _ := by
        congr 2
        rw [show M = ∑ j : s, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j x from (sum_coe_sort _ _).symm]
        exact Fintype.sum_of_injective e he _ _ (fun j hj ↦ by simp [data, Function.extend_apply' _ _ _ hj])
          (fun i ↦ by simp [data, he.extend_apply])
  · rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact hErr
  have hM := abs_weighted_int_sum_le s h (fun j ↦ t j x)
    (hi := hi) (c := hi) (by omega) (hb x).2
  rw [zpow_natCast] at hM
  have hP : (1 : ℝ) ≤ 2 ^ hi := one_le_pow₀ one_le_two
  have hQ : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have hz' : (2 : ℝ) ^ b * 4 ≤ 2 ^ z := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two hz
  rw [hE] at hErr
  have e := hErr.trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
  suffices hw : |(carry x : ℝ)| ≤ 2 ^ z by exact_mod_cast hw
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨a1, a2⟩ := abs_le.1 (show |(a x : ℝ)| ≤ 2 ^ b by exact_mod_cast (hb x).1)
  obtain ⟨m1, m2⟩ := abs_le.1 hM
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hQ),
    mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hz')]

theorem HasDyadicValuationApproximation.regroup_by_exponent {X} {a : X → ℤ} {IsDiscriminantCoprimePrime nextValidityPredicate : (X → ℤ) → Prop} {J lo hi acc z : ℕ}
    (hsum : ∀ (t : Fin J → X → ℤ) (s : Finset (Fin J)), (∀ j, IsDiscriminantCoprimePrime (t j)) → nextValidityPredicate (∑ j ∈ s, t j))
    (h : HasDyadicValuationApproximation a IsDiscriminantCoprimePrime J lo hi acc z) : HasDyadicValuationApproximation a nextValidityPredicate (lo + hi) lo hi acc z := by
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  have hg : ∀ j, (h j + lo).toNat < lo + hi := fun j ↦ by have := (ht j).2; omega
  let g : Fin J → Fin (lo + hi) := fun j ↦ ⟨_, hg j⟩
  refine ⟨fun e ↦ ∑ j with g j = e, t j, fun e ↦ ((e : ℕ) : ℤ) - lo, E, Z,
    fun e ↦ ⟨hsum t _ fun j ↦ (ht j).1, by beta_reduce; omega, by beta_reduce; omega⟩,
    fun x ↦ ?_⟩
  obtain ⟨H1, H2, hcarry⟩ := H x
  refine ⟨?_, H2, hcarry⟩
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
  have hs : coordinateCutSide (Q := Q) true ≠ 0 := fun h ↦ by
    simpa [coordinateCutSide, pairingTensor] using congrFun h fun _ ↦ q
  refine IsAsymptoticApproxRestriction.subexp_of_valuation_bounds
    (Integral.coordinateProduct fun i x ↦ by
      cases i <;> simp only [coordinateCutSide, pairingTensor] <;>
        split <;> first | exact ⟨1, rfl⟩ | exact ⟨0, rfl⟩)
    ((IsIntegralRestriction.component_restricts_direct_sum coordinateCutSide true).transportData.target_ne_zero hs)
    fun F hF ↦ ?_
  have hle := not_lt.1 fun hlt ↦ h ⟨F, hF, hlt⟩
  rw [val_pairing_tensor_eq F ![true, false, true, false] (by decide)]
  refine (mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (Real.log_natCast_nonneg _),
    ← val_pairing_tensor_eq F ![true, true, false, false] (by decide),
    ← val_pairing_tensor_eq F ![true, false, false, true] (by decide)]
  exact max_le (F.val_le_val_direct_sum coordinateCutSide id true)
    (F.val_le_val_direct_sum coordinateCutSide id false)

end

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  pairingTensor 0 1 2 3 (fun v ↦ (z v).1) * pairingTensor 0 3 1 2 fun v ↦ (z v).2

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

open Equiv Fin in
/-- Sign transformations of products of pairing tensors admit cycle terms within the combined alphabet bit budget. -/
theorem exists_cycle_term_of_sign_action (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, IsBoundedCycleTerm (L * l) f ∧ ∀ x,
      applySignMatrices (X := fun _ ↦ X) T (tensorFamilyProd (X := fun _ _ ↦ Q) fun k ↦ coordinateCutSide (ω k)) x = f x := by
  let e := piEquivPiSubtypeProd (fun k ↦ ω k = true) (fun _ : Fin l ↦ Q)
  let A := {k // ω k = true} → Q
  let B := {k // ¬ω k = true} → Q
  let C v x (a : A) (b : B) := T v x (e.symm (a, b))
  refine ⟨contractTensorWithCovector C, cycle_term_of_card_bounds C
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_
    (by simp [A, hQ, ← pow_mul]) (by simp [B, hQ, ← pow_mul]), fun x ↦ ?_⟩
  · rw [← mul_add, ← Fintype.card_sum, Fintype.card_congr (sumCompl fun k ↦ ω k = true), Fintype.card_fin]
  let g (p : A × A × B × B) :=
    ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)]
  rw [applySignMatrices, apply_local_matrices_eq_sum_of_inj _ _ x (fun p v ↦ e.symm (g p v))
    (fun p p' h ↦ ?_) fun y _ hy ↦ ?_]
  · simp [A, B, e, C, g, prod_pairings_eq_ring_reindex, ring, pairingTensor, contractTensorWithCovector,
      Fintype.sum_prod_type, prod_univ_four, mul_assoc]
  · have hg : g p = g p' := funext fun v ↦ e.symm.injective (congrFun h v)
    clear h
    simp_all [g, funext_iff, forall_fin_succ, Prod.ext_iff]
  · let y' v := e (y v)
    have hr : ring y' ≠ 0 := (prod_pairings_eq_ring_reindex ω y) ▸ hy
    refine ⟨((y' 0).1, (y' 2).1, (y' 0).2, (y' 1).2), funext fun v ↦ e.injective ?_⟩
    change e (e.symm _) = y' v
    rw [apply_symm_apply]
    simp [ring, pairingTensor] at hr
    fin_cases v <;> simp_all [g, Prod.ext_iff]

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
  have hD : approx_tensor_pow l (coordinateProduct (coordinateCutSide (Q := Q))) =
      ∑ ω : Fin l → Bool, tensorFamilyProd fun k ↦ tensorDirectSummand coordinateCutSide (ω k) := by
    funext z
    simp only [approx_tensor_pow, tensorFamilyProd, tensor_direct_sum_eq_sum, Finset.sum_apply]
    exact Fintype.prod_sum _
  have hT (j : Fin J) : applySignMatrices (A j) (approx_tensor_pow l (coordinateProduct coordinateCutSide)) x =
      ∑ ω, (f (j, ω) x : ℚ) := by
    rw [applySignMatrices, hD, apply_local_matrices_sum, Finset.sum_apply]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [apply_local_matrices_on_support _ (fun v (y : Fin l → Q) k ↦ (⟨ω k, y k⟩ : Σ _ : Bool, Q))
      (fun v y y' hy ↦ funext fun k ↦ by simpa using congrFun hy k) fun z hz v ↦ ?_]
    · refine Eq.trans ?_ (hfx (j, ω) x)
      simp only [tensorFamilyProd, tensor_summand_apply_mk]
      rfl
    · rw [tensorFamilyProd, prod_ne_zero_iff] at hz
      choose y hy using fun k ↦ mem_mk_range_of_summand_ne_zero (hz k (mem_univ _)) v
      exact ⟨y, funext hy⟩
  simpa [hS, hT, Fintype.sum_prod_type, sum_div] using hA x

end Shukta.FourPointObstruction.FourCycleContraction
end
end
