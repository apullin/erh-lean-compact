module

public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
public import Filtration.Partition.EntropyInputs
public import DigitFiltration.Equivariance.RankedActions
import PolynomialFiltration.GeneratedPairings

/-! Constructs finitary automorphisms realizing biorthogonal frames and projective triples and transports them along coordinate embeddings. -/

section
@[expose] public section
open Filter
noncomputable section
namespace Shukta.DigitFiltrations
variable (p : ℕ) [Fact p.Prime]
/-- The vector space of finitely supported sequences over the prime field. -/
abbrev DigitVector := ℕ →₀ ZMod p
/-- The algebraic dual of the vector space of finitely supported sequences over the prime field. -/
abbrev DigitCovector := Module.Dual (ZMod p) (DigitVector p)
def e (n : ℕ) : DigitVector p := Finsupp.single n 1
/-- Evaluates a finitely supported digit vector at one natural-number coordinate. -/
def coordinateCovector (n : ℕ) : DigitCovector p := Finsupp.lapply n
theorem eventually_fixes_basis_mul {g h : DigitVector p ≃ₗ[ZMod p] DigitVector p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := (hg.and hh).mono fun _ ⟨a, b⟩ ↦ (congrArg g b).trans a
theorem eventually_fixes_basis_inv {g : DigitVector p ≃ₗ[ZMod p] DigitVector p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := hg.mono fun _ h ↦ g.symm_apply_eq.2 h.symm
/-- The subgroup of linear automorphisms fixing all sufficiently late standard basis vectors. -/
def finitaryDigitAutomorphisms : Subgroup (DigitVector p ≃ₗ[ZMod p] DigitVector p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_fixes_basis_mul p
  one_mem' := Eventually.of_forall fun _ ↦ rfl
  inv_mem' := eventually_fixes_basis_inv p
/-- A covector is nonzero and vanishes on all sufficiently late basis vectors. -/
def IsFiniteNonzeroCovector (φ : DigitCovector p) := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
/-- Acts on a covector by precomposing it with the inverse linear automorphism. -/
abbrev contragredientAction (g : finitaryDigitAutomorphisms p) (φ : DigitCovector p) : DigitCovector p := φ ∘ₗ g.1.symm.toLinearMap
/-- Chooses a digit vector in the first two coordinates to represent a point of the projective line. -/
def projectiveDigitVector : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
/-- Chooses a covector supported on the first two coordinates that annihilates the vector representing the projective point. -/
def projectiveDigitCovector : OnePoint (ZMod p) → DigitCovector p
  | OnePoint.infty => coordinateCovector p 0
  | (s : ZMod p) => s • coordinateCovector p 0 - coordinateCovector p 1

private theorem finitaryDigitAutomorphisms.digit_basis_ext {g h : finitaryDigitAutomorphisms p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.basisSingleOne.ext H))
private theorem contragredient_eq_iff_apply {g : finitaryDigitAutomorphisms p} {φ ψ : DigitCovector p} : contragredientAction g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v :=
  g.1.dualMap.symm_apply_eq.trans (LinearMap.ext_iff.trans (forall_congr' fun _ ↦ eq_comm))
private theorem contragredient_eq_of_basis_evals {g : finitaryDigitAutomorphisms p} {φ ψ : DigitCovector p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    contragredientAction g φ = ψ := g.1.dualMap.symm_apply_eq.2 (Finsupp.basisSingleOne.ext h).symm
private theorem eventually_digit_coordinates_zero (v : DigitVector p) : ∀ᶠ n in atTop, v n = 0 := Nat.cofinite_eq_atTop ▸ by
  simpa using v.support.eventually_cofinite_notMem
theorem digit_basis_vector_ne_zero (n : ℕ) : e p n ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem coordinate_covector_apply_basis (i j : ℕ) : coordinateCovector p i (e p j) = if i = j then 1 else 0 := Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)
theorem coordinate_covector_is_finite (n : ℕ) : IsFiniteNonzeroCovector p (coordinateCovector p n) := ⟨DFunLike.ne_iff.2 ⟨e p n, by simp⟩,
    (eventually_gt_atTop n).mono fun _ h ↦ by simp [h.ne]⟩
theorem IsFiniteNonzeroCovector.contragredientAction {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) g : IsFiniteNonzeroCovector p (contragredientAction g φ) :=
  ⟨g.1.symm.dualMap.map_ne_zero_iff.2 h.1,
      ((eventually_fixes_basis_inv p g.2).and h.2).mono fun _ ⟨a, b⟩ ↦ (congrArg φ a).trans b⟩
theorem IsFiniteNonzeroCovector.smul {φ} (h : IsFiniteNonzeroCovector p φ) {c : ZMod p} (hc : c ≠ 0) : IsFiniteNonzeroCovector p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn ↦ by simp [hn]⟩
/-- Includes two coordinates into the first two digit basis directions in reverse order. -/
private def includeProjectivePlane : (Fin 2 → ZMod p) →ₗ[ZMod p] DigitVector p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
/-- Projects a digit vector to its first two coordinates in reverse order. -/
private def projectProjectivePlane : DigitVector p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordinateCovector p 1, coordinateCovector p 0]
theorem projective_vector_ne_zero (s : OnePoint (ZMod p)) : projectiveDigitVector s ≠ 0 := by
  cases s
  · exact digit_basis_vector_ne_zero 1
  · intro h
    simpa [projectiveDigitVector] using congrArg (coordinateCovector p 0) h
theorem projective_covector_is_finite (s : OnePoint (ZMod p)) : IsFiniteNonzeroCovector p (projectiveDigitCovector s) := by
  cases s
  · exact coordinate_covector_is_finite 0
  · exact ⟨DFunLike.ne_iff.2 ⟨e p 1, by simp [projectiveDigitCovector]⟩,
      (eventually_gt_atTop 1).mono fun n hn ↦ by
        simp (disch := omega) [projectiveDigitCovector, ite_eq_right]⟩
theorem projective_covector_eval_eq_zero_iff {s t : OnePoint (ZMod p)} : projectiveDigitCovector s (projectiveDigitVector t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [projectiveDigitVector, projectiveDigitCovector, sub_eq_zero]
theorem finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in atTop, contragredientAction g (coordinateCovector p n) = coordinateCovector p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  filter_upwards [eventually_all.2 fun m : Fin N ↦ eventually_digit_coordinates_zero (g.1 (e p m)),
    eventually_ge_atTop N] with n hn hNn
  refine contragredient_eq_of_basis_evals fun m ↦ ?_
  rcases lt_or_ge m N with hm | hm
  · rw [coordinate_covector_apply_basis, ite_eq_right (by omega)]
    exact hn ⟨m, hm⟩
  · rw [hN m hm]
open Fin in
/-- A finite biorthogonal frame of vectors and finite covectors is the image of the standard frame under a finitary automorphism. -/
theorem finitaryDigitAutomorphisms.exists_finitary_map_standard_frame {n : ℕ} (v : Fin n → DigitVector p) (φ : Fin n → DigitCovector p)
    (hφ : ∀ i, IsFiniteNonzeroCovector p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : finitaryDigitAutomorphisms p, ∀ i : Fin n, g.1 (e p i) = v i ∧ contragredientAction g (coordinateCovector p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦ (hφ i).2.and (eventually_digit_coordinates_zero (v i)))
  let b a (i : Fin n) := e p (a + i)
  let c a (i : Fin n) := coordinateCovector p (a + i)
  let M := N + n
  obtain ⟨g, hg, hg', hgf⟩ := LinearFrames.exists_equiv_of_biorthogonal_frames
    (b 0) (b M) (c 0) (c M) (by simp [b, c, val_inj]) (by simp [b, c, val_inj])
    (by intros; simp [b, c, M]; omega) (by intros; simp [b, c, M]; omega)
  obtain ⟨k, hk, hk', hkf⟩ := LinearFrames.exists_equiv_of_biorthogonal_frames
    (b M) v (c M) φ (by simp [b, c, val_inj]) h
    (fun i j ↦ (hN _ (by omega) j).2) (fun i j ↦ (hN _ (by omega) i).1)
  refine ⟨⟨k * g, (eventually_ge_atTop (M + n)).mono fun m hm ↦ ?_⟩,
    fun i ↦ ⟨by simpa [b] using (congrArg k (hg i)).trans (hk i),
      LinearMap.ext fun x ↦ by simpa [c] using! (hg' i (k.symm x)).trans (hk' i x)⟩⟩
  have hc (i : Fin n) : c M i (e p m) = 0 := by simp [c]; omega
  rw [LinearEquiv.mul_apply, hgf _ (by intro; simp [c]; omega) hc]
  exact hkf _ hc (fun i ↦ (hN m (by omega) i).1)
/-- Linearly independent digit vectors have finite nonzero covectors with Kronecker-delta evaluations. -/
theorem exists_finite_biorthogonal_covectors {n : ℕ} v (statusFlagWeight : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → DigitCovector p, (∀ i, IsFiniteNonzeroCovector p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := LinearFrames.exists_biorthogonal_linear_forms v statusFlagWeight
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j ↦ eventually_digit_coordinates_zero (v j))
  let F := Submodule.subtype _ ∘ₗ Finsupp.restrictDom (ZMod p) (ZMod p) (Set.Iio N)
  have hF j : F (v j) = v j := (Finsupp.filter_eq_self_iff ..).2 fun m hm ↦
    lt_of_not_ge fun h ↦ hm (hN m h j)
  exact ⟨fun i ↦ φ i ∘ₗ F, fun i ↦ ⟨DFunLike.ne_iff.2 ⟨v i, by simp [hF, hφ]⟩,
    (eventually_ge_atTop N).mono fun m hm ↦ by simp [F, e, not_lt.2 hm]⟩, fun i j ↦ by simp [hF, hφ]⟩
/-- Linearly independent digit covectors have digit vectors with Kronecker-delta evaluations. -/
theorem exists_digit_vectors_dual_to_covectors {n} (φ : Fin n → DigitCovector p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → DigitVector p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := LinearFrames.exists_dual_frame_vectors φ hφ
/-- A finitary automorphism realizes a projective triple map on vector and covector representatives and fixes the remaining basis coordinates. -/
theorem finitaryDigitAutomorphisms.exists_finitary_projective_triple_map {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : finitaryDigitAutomorphisms p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ contragredientAction g (coordinateCovector p n) = coordinateCovector p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (projectiveDigitVector c) = r • projectiveDigitVector (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ contragredientAction g (projectiveDigitCovector c) = r • projectiveDigitCovector (π c) := open LinearFrames in by
  have hpr x : projectProjectivePlane (includeProjectivePlane (p := p) x) = x := by
    ext i
    fin_cases i <;> simp [projectProjectivePlane, includeProjectivePlane]
  obtain ⟨γ, hs, ht, hu⟩ := exists_gl_smul_projective_triples h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := exists_extend_linear_equiv_hom hpr
  let L := γ.toLin.toLinearEquiv
  have hf n (hn : 2 ≤ n) : ρ L (e p n) = e p n := by
    suffices projectProjectivePlane (e p n) = 0 by simp [hρ, this]
    ext i
    fin_cases i <;> simp (disch := omega) [projectProjectivePlane, ite_eq_right]
  let g : finitaryDigitAutomorphisms p := ⟨ρ L, eventually_atTop.2 ⟨2, hf⟩⟩
  have hv s : projectiveDigitVector (p := p) s = includeProjectivePlane (rep s) := by
    cases s <;> simp [projectiveDigitVector, includeProjectivePlane]
  have hw s v : projectiveDigitCovector (p := p) s v =
      wedgeDeterminant (rep s) (projectProjectivePlane v) := by
    cases s <;> simp [projectiveDigitCovector, wedgeDeterminant, projectProjectivePlane]
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun _ ↦ rfl, fun n hn ↦ ⟨hf n hn, ?_⟩, fun c ↦ ?_⟩
  · exact contragredient_eq_iff_apply.2 fun v ↦ by
      simp (disch := omega) [g, hρ, includeProjectivePlane, ite_eq_right]
  · obtain ⟨r, hr0, hr⟩ := exists_gl_mulVec_rep_eq_smul γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero γ.det_ne_zero) hr0,
      contragredient_eq_iff_apply.2 fun v ↦ ?_⟩
    · simp only [g, hρ, hv, hpr, ← map_add, add_sub_cancel, ← map_smul]
      exact congrArg includeProjectivePlane hr
    · have hd : r * projectiveDigitCovector (γ • c) (g.1 v) = γ.val.det * projectiveDigitCovector c v := by
        simp only [hw, g, hρ, map_add, hpr, add_sub_cancel]
        erw [← wedge_determinant_mulVec, hr, wedge_determinant_smul_left]
        rfl
      simp [mul_assoc, hd, γ.det_ne_zero]
theorem eventually_domLCongr_fixes_basis (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ finitaryDigitAutomorphisms p := h.mono fun n hn ↦ by simp [e, hn]
/-- Realizes an eventually identity permutation of coordinates as a finitary linear automorphism. -/
def finitaryPermutationAction (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : finitaryDigitAutomorphisms p := ⟨_, eventually_domLCongr_fixes_basis σ h⟩
theorem eventually_swap_apply_eq_self (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := (eventually_gt_atTop (max i j)).mono fun _ h ↦
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
/-- Swaps two basis coordinates and fixes every other basis vector. -/
def finitaryBasisSwap (p : ℕ) [Fact p.Prime] (i j : ℕ) : finitaryDigitAutomorphisms p := finitaryPermutationAction (Equiv.swap i j) (eventually_swap_apply_eq_self i j)
@[simp] theorem finitary_permutation_apply_basis (σ h n) : (finitaryPermutationAction (p := p) σ h).1 (e p n) = e p (σ n) := Finsupp.domLCongr_single ..
@[simp] theorem finitary_perm_action_coordinate_covector (σ h n) : contragredientAction (finitaryPermutationAction (p := p) σ h) (coordinateCovector p n) = coordinateCovector p (σ n) := rfl
/-- Reindexes a finitely supported vector along an embedding of its coordinates. -/
def embedDigitVector (ι : ℕ ↪ ℕ) : DigitVector p →ₗ[ZMod p] DigitVector p := Finsupp.lmapDomain _ _ ι
/-- Reindexes a covector along a coordinate embedding by precomposing it with restriction to the embedded coordinates. -/
def embedDigitCovector (ι : ℕ ↪ ℕ) (φ : DigitCovector p) : DigitCovector p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
/-- Embeds each natural-number coordinate into its successor. -/
def succIndexEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem succ_index_embedding_apply (n : ℕ) : succIndexEmbedding n = n + 1 := rfl
/-- Restricts a finitely supported vector to the coordinates selected by an index embedding. -/
private def pullDigitCoordinates (ι : ℕ ↪ ℕ) : DigitVector p →ₗ[ZMod p] DigitVector p := Finsupp.lcomapDomain ι ι.injective
private theorem pull_coords_embed_coords (ι : ℕ ↪ ℕ) (v : DigitVector p) : pullDigitCoordinates ι (embedDigitVector ι v) = v :=
  Finsupp.comapDomain_mapDomain ι ι.injective v
/-- An eventual property along an embedding also holds eventually on all indices if it holds everywhere outside its range. -/
private theorem eventually_of_embedding_and_off_range (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  exact (h.image ι).subset (by grind)
@[simp] theorem embed_digit_vector_basis (ι : ℕ ↪ ℕ) (n) : embedDigitVector ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem embed_coordinate_covector (ι : ℕ ↪ ℕ) (n) : embedDigitCovector ι (coordinateCovector p n) = coordinateCovector p (ι n) := rfl
@[simp] theorem embed_covector_apply_embed_vector (ι : ℕ ↪ ℕ) (φ : DigitCovector p) (v) : embedDigitCovector ι φ (embedDigitVector ι v) = φ v :=
  congrArg φ (pull_coords_embed_coords ι v)
theorem embed_digit_vector_injective (ι : ℕ ↪ ℕ) : Function.Injective (embedDigitVector (p := p) ι) :=
  Finsupp.mapDomain_injective ι.injective
theorem IsFiniteNonzeroCovector.embedDigitCovector {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) ι : IsFiniteNonzeroCovector p (embedDigitCovector ι φ) := ⟨fun h0 ↦ h.1 (LinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun h0 (embedDigitVector ι v)),
    eventually_of_embedding_and_off_range ι (h.2.mono fun n hn ↦ by simpa [← embed_digit_vector_basis] using hn)
      fun n hn ↦ by simp [DigitFiltrations.embedDigitCovector, e, hn]⟩
/-- Every index embedding gives an automorphism homomorphism acting by the transported action on its image and fixing the other basis vectors. -/
theorem exists_finitary_reindex_hom (ι : ℕ ↪ ℕ) : ∃ ρ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p, ∀ g,
    (∀ v, (ρ g).1 (embedDigitVector ι v) = embedDigitVector ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := LinearFrames.exists_extend_linear_equiv_hom (pull_coords_embed_coords (p := p) ι)
  have hf g n (h : n ∉ Set.range ι) : ρ g (e p n) = e p n := by
    simp [hρ, pullDigitCoordinates, e, h]
  have he g v : ρ g (embedDigitVector ι v) = embedDigitVector ι (g v) := by
    simp [hρ, pull_coords_embed_coords]
  have hm (g : finitaryDigitAutomorphisms p) :=
    eventually_of_embedding_and_off_range ι (Eventually.mono g.2 fun n hn ↦ by
      rw [← embed_digit_vector_basis, he, hn]) (hf g.1)
  exact ⟨(ρ.comp (finitaryDigitAutomorphisms p).subtype).codRestrict _ hm, fun _ ↦ ⟨he _, hf _⟩⟩
/-- Transports finitary automorphisms along an index embedding and extends them by the identity off its image. -/
def reindexFinitaryAutomorphism (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p := (exists_finitary_reindex_hom ι).choose
theorem reindex_finitary_apply_embed (ι : ℕ ↪ ℕ) (g : finitaryDigitAutomorphisms p) (v) : (reindexFinitaryAutomorphism p ι g).1 (embedDigitVector ι v) = embedDigitVector ι (g.1 v) :=
  ((exists_finitary_reindex_hom ι).choose_spec g).1 v
theorem reindex_finitary_fixes_basis_off_range (ι : ℕ ↪ ℕ) g {n} (h : n ∉ Set.range ι) : (reindexFinitaryAutomorphism p ι g).1 (e p n) = e p n
    := ((exists_finitary_reindex_hom ι).choose_spec g).2 n h
theorem embed_covector_action (ι : ℕ ↪ ℕ) (g : finitaryDigitAutomorphisms p) (φ) : contragredientAction (reindexFinitaryAutomorphism p ι g) (embedDigitCovector ι φ) = embedDigitCovector ι (contragredientAction g φ)
    := contragredient_eq_of_basis_evals fun n ↦ by
  obtain ⟨k, rfl⟩ | hn := em (n ∈ Set.range ι)
  · simp [← embed_digit_vector_basis, reindex_finitary_apply_embed]
  · rw [reindex_finitary_fixes_basis_off_range ι g hn]
    simp [embedDigitCovector, e, hn]
theorem reindex_finitary_fixes_covector_off_range (ι : ℕ ↪ ℕ) g {n} (h : n ∉ Set.range ι) :
    contragredientAction (reindexFinitaryAutomorphism p ι g) (coordinateCovector p n) = coordinateCovector p n := contragredient_eq_of_basis_evals fun m ↦ by
  obtain ⟨k, rfl⟩ | hm := em (m ∈ Set.range ι)
  · rw [← embed_digit_vector_basis, reindex_finitary_apply_embed]
    simp [coordinateCovector, embedDigitVector,
      h, Finsupp.mapDomain_of_notMem_range]
  · rw [reindex_finitary_fixes_basis_off_range ι g hm]
theorem reindex_finitary_swap (ι : ℕ ↪ ℕ) (i j) : reindexFinitaryAutomorphism p ι (finitaryBasisSwap p i j) = finitaryBasisSwap p (ι i) (ι j) := finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ by
  obtain ⟨k, rfl⟩ | hn := em (n ∈ Set.range ι)
  · rw [← embed_digit_vector_basis, reindex_finitary_apply_embed]
    simp [finitaryBasisSwap, ι.injective.swap_apply]
  · simp [reindex_finitary_fixes_basis_off_range ι _ hn, finitaryBasisSwap, Equiv.swap_apply_def]
    grind
/-- Fixing both the first basis vector and its covector makes an automorphism the successor reindexing of a finitary automorphism. -/
theorem exists_reindex_succ_of_fixes_first (g : finitaryDigitAutomorphisms p) (h : g.1 (e p 0) = e p 0) (h' : contragredientAction g (coordinateCovector p 0) = coordinateCovector
    p 0) :
    ∃ g', reindexFinitaryAutomorphism p succIndexEmbedding g' = g := open Finsupp in by
  let i := succIndexEmbedding
  let A := pullDigitCoordinates (p := p) i
  let B := embedDigitVector (p := p) i
  have hE {v} (h : coordinateCovector p 0 v = 0) : B (A v) = v :=
    (mapDomain_comapDomain_nat_add_one v).trans (erase_of_notMem_support (notMem_support_iff.2 h))
  have h0 : 0 ∉ Set.range i := by simp [i, Set.mem_range]
  have hz v : coordinateCovector p 0 (B v) = 0 := mapDomain_of_notMem_range _ _ h0
  have he v := hE ((contragredient_eq_iff_apply.1 h' (B v)).trans (hz v))
  have hi v := hE (v := g.1.symm (B v)) ((LinearMap.congr_fun h' _).trans (hz v))
  refine ⟨⟨.ofLinearMap (A ∘ₗ g.1 ∘ₗ B) (A ∘ₗ g.1.symm ∘ₗ B)
    (LinearMap.ext fun v ↦ by simp [hi, A, B, pull_coords_embed_coords])
    (LinearMap.ext fun v ↦ by simp [he, A, B, pull_coords_embed_coords]),
    (i.injective.nat_tendsto_atTop.eventually g.2).mono fun n hn ↦ ?_⟩,
    finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ ?_⟩
  · change A (g.1 (B (e p n))) = _
    simpa only [B, embed_digit_vector_basis, hn] using pull_coords_embed_coords i (e p n)
  · cases n with
    | zero => exact (reindex_finitary_fixes_basis_off_range _ _ h0).trans h.symm
    | succ n =>
      erw [← embed_digit_vector_basis i n, reindex_finitary_apply_embed]
      exact he _
open Equiv in
theorem scalar_extension_compatibility (ι : ℕ ↪ ℕ) : ∃ c : ℕ → finitaryDigitAutomorphisms p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = embedDigitVector ι v) ∧
    (∀ φ, IsFiniteNonzeroCovector p φ → ∀ᶠ n in atTop, contragredientAction (c n) φ = embedDigitCovector ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reindexFinitaryAutomorphism p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ contragredientAction (c n) (coordinateCovector p (f n)) = coordinateCovector p m := by
  have hp n : ∃ σ : Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
    induction n with
    | zero => exact ⟨1, .of_forall fun _ ↦ rfl, fun i hi ↦ by omega⟩
    | succ n ih =>
      obtain ⟨σ, hs, h⟩ := ih
      refine ⟨swap (σ n) (ι n) * σ, ?_, fun i hi ↦ ?_⟩
      · filter_upwards [hs, eventually_swap_apply_eq_self (σ n) (ι n)] with x h1 h2
        simp [h1, h2]
      · grind [Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq]
  choose σ hf hs using hp
  let c n := finitaryPermutationAction (p := p) (σ n) (hf n)
  have hv v : ∀ᶠ n in atTop, (c n).1 v = embedDigitVector ι v :=
    ((v.support.eventually_all).2 fun m _ ↦ (eventually_gt_atTop m).mono (hs · m)).mono
      fun n h ↦ (Finsupp.equivMapDomain_eq_mapDomain (σ n) v).trans (Finsupp.mapDomain_congr h)
  have tail {n N m} (hn : N ≤ n) (hm : N ≤ m) :
      (∃ k ≥ N, ι k = σ n m) ∨ σ n m ∉ Set.range ι := by
    specialize hs n
    grind [apply_eq_iff_eq]
  refine ⟨c, hv, fun φ hφ ↦ ?_, fun g ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    refine (eventually_ge_atTop N).mono fun n hn ↦ contragredient_eq_of_basis_evals fun m ↦ ?_
    simp only [c, finitary_permutation_apply_basis]
    rcases lt_or_ge m N with hm | hm
    · simp [hs n m (hm.trans_le hn), ← embed_digit_vector_basis]
    · rw [hN m hm]
      obtain ⟨k, hk, he⟩ | hk := tail hn hm
      · simp [← he, ← embed_digit_vector_basis, hN k hk]
      · simp [embedDigitCovector, e, hk]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    filter_upwards [eventually_ge_atTop N, eventually_all.2 fun m : Fin N ↦ hv (g.1 (e p m))] with n hn h
    refine mul_inv_eq_iff_eq_mul.2 (finitaryDigitAutomorphisms.digit_basis_ext fun m ↦ ?_)
    simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, c, finitary_permutation_apply_basis]
    rcases lt_or_ge m N with hm | hm
    · simpa [hs n m (hm.trans_le hn), ← embed_digit_vector_basis, reindex_finitary_apply_embed] using h ⟨m, hm⟩
    · simp only [hN m hm, finitary_permutation_apply_basis]
      obtain ⟨k, hk, he⟩ | hk := tail hn hm
      · rw [← he, ← embed_digit_vector_basis, reindex_finitary_apply_embed, hN k hk]
      · rw [reindex_finitary_fixes_basis_off_range ι _ hk]
  · exact ⟨_, tendsto_atTop_mono (fun n ↦ le_of_not_gt fun h ↦ hm
      ⟨_, (hs n _ h).symm.trans ((σ n).apply_symm_apply m)⟩) tendsto_id, fun n ↦ by simp [c]⟩
/-- Forms the linear functional given by the coordinate pairing with a finitely supported vector. -/
def coordinateDualCovector (u : DigitVector p) : DigitCovector p := Finsupp.linearCombination (ZMod p) u

private theorem coordinate_dual_injective : Function.Injective (coordinateDualCovector (p := p)) :=
  fun u w h ↦ Finsupp.ext fun n ↦ by
    simpa [coordinateDualCovector, e] using LinearMap.congr_fun h (e p n)
/-- A covector admits a vector whose coordinate dual equals it whenever the covector is finite and nonzero. -/
theorem exists_coeff_vector_of_finite_covector (φ : DigitCovector p) : ∃ u : DigitVector p, IsFiniteNonzeroCovector p φ → coordinateDualCovector u = φ := by
  by_cases h : IsFiniteNonzeroCovector p φ
  · exact ⟨.ofSupportFinite _ (eventually_cofinite.1 (Nat.cofinite_eq_atTop.symm ▸ h.2)),
      fun _ ↦ Finsupp.basisSingleOne.ext fun n ↦ by simp [coordinateDualCovector, e]⟩
  · exact ⟨0, fun h' ↦ (h h').elim⟩
/-- Chooses the finitely supported coefficient vector of a covector that is nonzero and vanishes on all sufficiently late basis vectors. -/
def covectorCoefficientVector (φ : DigitCovector p) : DigitVector p := (exists_coeff_vector_of_finite_covector φ).choose
theorem coordinate_dual_coeff_vector {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) : coordinateDualCovector (covectorCoefficientVector φ) = φ :=
  (exists_coeff_vector_of_finite_covector φ).choose_spec h
theorem coordinate_dual_is_finite_of_ne_zero {u : DigitVector p} (h : u ≠ 0) : IsFiniteNonzeroCovector p (coordinateDualCovector u) := ⟨fun h0 ↦ h (coordinate_dual_injective (by simpa [coordinateDualCovector] using h0)),
    (eventually_digit_coordinates_zero u).mono fun n ↦ by simp [coordinateDualCovector, e]⟩
theorem coeff_vector_coordinate_dual {u : DigitVector p} (h : u ≠ 0) : covectorCoefficientVector (coordinateDualCovector u) = u :=
  coordinate_dual_injective (coordinate_dual_coeff_vector (coordinate_dual_is_finite_of_ne_zero h))
theorem covector_coeff_vector_ne_zero {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) : covectorCoefficientVector φ ≠ 0 := fun h0 ↦ h.1 (by
    simpa [h0, coordinateDualCovector] using (coordinate_dual_coeff_vector h).symm)
theorem coordinate_dual_add (u v : DigitVector p) : coordinateDualCovector (u + v) = coordinateDualCovector u + coordinateDualCovector v := map_add (Finsupp.bilinearCombination _ (ZMod p)) _ _
theorem coordinate_dual_smul (c : ZMod p) (u : DigitVector p) : coordinateDualCovector (c • u) = c • coordinateDualCovector u := map_smul (Finsupp.bilinearCombination _ (ZMod p)) _ _
@[simp] theorem coordinate_dual_basis (n) : coordinateDualCovector (e p n) = coordinateCovector p n := LinearMap.ext fun v ↦ by
  simp [coordinateDualCovector, coordinateCovector, e, Finsupp.single_eq_pi_single]
/-- The linear map taking a digit vector to its coordinate dual covector. -/
private def coordinateDualLinearMap : DigitVector p →ₗ[ZMod p] DigitCovector p where
  toFun := coordinateDualCovector
  map_add' := coordinate_dual_add
  map_smul' := coordinate_dual_smul
theorem coordinate_dual_apply_comm (u v : DigitVector p) : coordinateDualCovector u v = coordinateDualCovector v u := LinearMap.congr_fun (Finsupp.basisSingleOne.ext
    (f₂ := LinearMap.applyₗ u ∘ₗ coordinateDualLinearMap) fun n ↦ by
      simp [coordinateDualLinearMap, coordinateDualCovector, Finsupp.single_eq_pi_single]) v
@[simp] theorem coeff_vector_coordinate_covector (n) : covectorCoefficientVector (coordinateCovector p n) = e p n := by rw [← coordinate_dual_basis, coeff_vector_coordinate_dual (digit_basis_vector_ne_zero n)]
theorem coordinate_dual_embed (ι : ℕ ↪ ℕ) (u : DigitVector p) : coordinateDualCovector (embedDigitVector ι u) = embedDigitCovector ι (coordinateDualCovector u) := LinearMap.ext fun v ↦
    (coordinate_dual_apply_comm _ _).trans ((Finsupp.linearCombination_mapDomain _ ι u).trans
      (coordinate_dual_apply_comm (pullDigitCoordinates ι v) u))
/-- There is an automorphism homomorphism whose contragredient action on coordinate covectors agrees with the original action on their vectors. -/
theorem exists_contragredient_transpose_hom : ∃ τ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p, ∀ g u, contragredientAction (τ g) (coordinateDualCovector u) = coordinateDualCovector (g.1 u) := open LinearMap in by
  let T g := Finsupp.linearCombination (ZMod p) fun n ↦ covectorCoefficientVector (contragredientAction g (coordinateCovector p n))
  have hT g v : coordinateDualCovector (T g v) = contragredientAction g (coordinateDualCovector v) := by
    have h : coordinateDualLinearMap ∘ₗ T g = g.1.symm.toLinearMap.dualMap ∘ₗ coordinateDualLinearMap :=
      Finsupp.basisSingleOne.ext fun n ↦ by
        change coordinateDualCovector (T g (e p n)) = contragredientAction g (coordinateDualCovector (e p n))
        rw [coordinate_dual_basis]
        simp [T, e, coordinate_dual_coeff_vector ((coordinate_covector_is_finite n).contragredientAction g)]
    exact LinearMap.congr_fun h v
  refine ⟨((GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp
    (MonoidHom.toHomUnits {
      toFun := T
      map_one' := ext fun v ↦ coordinate_dual_injective (hT 1 v)
      map_mul' := fun g h ↦ ext fun v ↦ coordinate_dual_injective (by
        simp only [Module.End.mul_apply, hT]; rfl) })).codRestrict _ ?_,
    fun g u ↦ contragredient_eq_iff_apply.2 fun w ↦ ?_⟩
  · intro g
    filter_upwards [finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g] with n hn
    change T g (e p n) = _
    exact coordinate_dual_injective (by simp [hT, hn])
  · change coordinateDualCovector (g.1 u) (T g w) = _
    simp [coordinate_dual_apply_comm (g.1 u), hT, coordinate_dual_apply_comm w]
def matrixDefectLogSum (p : ℕ) [Fact p.Prime] : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p := exists_contragredient_transpose_hom.choose
theorem contragredient_transpose_coordinate_dual (g : finitaryDigitAutomorphisms p) (u) : contragredientAction (matrixDefectLogSum p g) (coordinateDualCovector u) = coordinateDualCovector (g.1 u) :=
  exists_contragredient_transpose_hom.choose_spec g u
private theorem coordinate_dual_transpose_apply (g : finitaryDigitAutomorphisms p) (v) : coordinateDualCovector ((matrixDefectLogSum p g).1 v) = contragredientAction g (coordinateDualCovector v) := LinearMap.ext fun w ↦ by
  simpa [coordinate_dual_apply_comm w, coordinate_dual_apply_comm (g.1.symm w)] using
    contragredient_eq_iff_apply.1 (contragredient_transpose_coordinate_dual g (g.1.symm w)) v
theorem contragredient_transpose_involutive (g : finitaryDigitAutomorphisms p) : matrixDefectLogSum p (matrixDefectLogSum p g) = g :=
  finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ coordinate_dual_injective (by
      rw [coordinate_dual_transpose_apply, contragredient_transpose_coordinate_dual])
theorem transpose_apply_covector_coeff_vector (g : finitaryDigitAutomorphisms p) {φ} (h : IsFiniteNonzeroCovector p φ) : (matrixDefectLogSum p g).1 (covectorCoefficientVector φ) = covectorCoefficientVector (contragredientAction g φ) := coordinate_dual_injective (by
  simp [coordinate_dual_transpose_apply, coordinate_dual_coeff_vector, h, h.contragredientAction g])
theorem transpose_reindex_finitary (ι : ℕ ↪ ℕ) (g : finitaryDigitAutomorphisms p) : matrixDefectLogSum p (reindexFinitaryAutomorphism p ι g) = reindexFinitaryAutomorphism p ι (matrixDefectLogSum p g) := finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ coordinate_dual_injective (by
  rw [coordinate_dual_transpose_apply, coordinate_dual_basis]
  obtain ⟨k, rfl⟩ | hn := em (n ∈ Set.range ι)
  · rw [← embed_coordinate_covector, embed_covector_action, ← embed_digit_vector_basis, reindex_finitary_apply_embed]
    simp [coordinate_dual_embed, coordinate_dual_transpose_apply]
  · simp [reindex_finitary_fixes_covector_off_range ι g hn, reindex_finitary_fixes_basis_off_range ι _ hn])
end Shukta.DigitFiltrations
end
namespace Shukta.DigitFiltrations.ProjectivePlanePairs
section ProjectivePlaneFiltrationData
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (shearTransform : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale shearTransform
theorem plane_pairing_smul_add_eq {u v} (hu : u ∈ P) (statusFlagWeight : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := shearTransform _ (P.smul_mem a hu) _ (P.smul_mem b statusFlagWeight)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
/-- A symmetric scale-invariant pairing with the shear property is invariant under an invertible two-by-two basis change. -/
theorem plane_pairing_eq_of_basis_change {u v} (hu : u ∈ P) (statusFlagWeight : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [plane_pairing_smul_add_eq symm scale shearTransform statusFlagWeight (P.add_mem (P.smul_mem a hu) (P.smul_mem b statusFlagWeight)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := plane_pairing_smul_add_eq symm scale shearTransform hu statusFlagWeight h ha b
open Submodule in
/-- A pairing satisfying the plane invariance conditions agrees on pairs spanning the same plane. -/
theorem pairing_eq_of_span_eq {u v u' v'} (hu : u ∈ P) (statusFlagWeight : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : span k {u, v} = span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, span k {x, y} = span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs ↦ by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) ↦ mem_span_pair.1
      (hs.ge (subset_span hq) : q ∈ span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      plane_pairing_smul_add_eq symm scale shearTransform hu statusFlagWeight h (right_ne_zero_of_mul hbc) d]
  · exact (plane_pairing_eq_of_basis_change symm scale shearTransform hu statusFlagWeight h ha det).symm
end ProjectivePlaneFiltrationData
variable {p : ℕ} [Fact p.Prime] {u v : DigitVector p} {φ ψ : DigitCovector p}
/-- Two finite nonzero covectors evaluate nontrivially on their respective vectors and vanish on the other vectors. -/
structure IsBiorthogonalPair (u v : DigitVector p) (φ ψ : DigitCovector p) : Prop where
  integrable_point_from_shifted_base : IsFiniteNonzeroCovector p φ
  integrable_shifted_point_from_base : IsFiniteNonzeroCovector p ψ
  first_diagonal_eval_ne_zero : φ u ≠ 0
  second_diagonal_eval_ne_zero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem IsBiorthogonalPair.symm (h : IsBiorthogonalPair u v φ ψ) : IsBiorthogonalPair v u ψ φ :=
  ⟨h.integrable_shifted_point_from_base, h.integrable_point_from_shifted_base, h.second_diagonal_eval_ne_zero, h.first_diagonal_eval_ne_zero, h.eq₂, h.eq₁⟩
theorem is_biorthogonal_pair_basis {i j : ℕ} (h : i ≠ j) : IsBiorthogonalPair (e p i) (e p j) (coordinateCovector p i) (coordinateCovector p j) :=
  ⟨coordinate_covector_is_finite i, coordinate_covector_is_finite j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
/-- Distinct projective points and their cross-assigned annihilating covectors form a biorthogonal pair. -/
theorem is_biorthogonal_pair_projective {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    IsBiorthogonalPair (projectiveDigitVector s) (projectiveDigitVector t) (projectiveDigitCovector t) (projectiveDigitCovector s) :=
  ⟨projective_covector_is_finite t, projective_covector_is_finite s, fun h' ↦ h (projective_covector_eval_eq_zero_iff.mp h').symm,
    fun h' ↦ h (projective_covector_eval_eq_zero_iff.mp h'), projective_covector_eval_eq_zero_iff.mpr rfl, projective_covector_eval_eq_zero_iff.mpr rfl⟩
open Submodule in
theorem span_pair_eq_span_add_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    span k {x, y} = span k {x + c • y, y} := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem span_digit_basis_eq_projective (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {projectiveDigitVector c, projectiveDigitVector OnePoint.infty} :=
  span_pair_eq_span_add_smul (e p 0) (e p 1) c
open Submodule in
theorem span_coordinate_covectors_eq_projective (c : ZMod p) : span (ZMod p) {coordinateCovector p 0, coordinateCovector p 1} =
    span (ZMod p) {projectiveDigitCovector OnePoint.infty, projectiveDigitCovector c} := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, mem_span_pair]
  exacts [⟨1, 0, by simp [projectiveDigitCovector]⟩, ⟨c, -1, by simp [projectiveDigitCovector]⟩, ⟨1, 0, by simp [projectiveDigitCovector]⟩,
    ⟨c, -1, by simp [projectiveDigitCovector, sub_eq_add_neg]⟩]
/-- A normalized biorthogonal pair arises from the first two standard vector and covector coordinates under a finitary automorphism. -/
theorem IsBiorthogonalPair.exists_finitary_map_normalized_pair (h : IsBiorthogonalPair u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : finitaryDigitAutomorphisms p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ contragredientAction g (coordinateCovector p 0) = φ ∧ contragredientAction g (coordinateCovector p 1) = ψ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 2) ![u, v] ![φ, ψ]
    (fun i ↦ by fin_cases i; exacts [h.integrable_point_from_shifted_base, h.integrable_shifted_point_from_base])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
/-- Independent digit vectors can be completed by finite covectors forming a normalized biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_indep (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, IsBiorthogonalPair u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := exists_finite_biorthogonal_covectors (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
/-- Independent finite covectors can be completed by vectors forming a normalized biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_dual_indep (hφ : IsFiniteNonzeroCovector p φ) (hψ : IsFiniteNonzeroCovector p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, IsBiorthogonalPair u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := exists_digit_vectors_dual_to_covectors (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
/-- A nonzero vector in the kernel of a linear form is independent of a vector on which that form is nonzero. -/
theorem pair_independent_of_eval_ne_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem IsBiorthogonalPair.indep_generated_of_disjoint_supports (h : IsBiorthogonalPair u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  pair_independent_of_eval_ne_zero φ h.first_diagonal_eval_ne_zero (fun statusFlagWeight ↦ h.second_diagonal_eval_ne_zero (by rw [statusFlagWeight, map_zero])) h.eq₁
theorem IsBiorthogonalPair.indep' (h : IsBiorthogonalPair u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  pair_independent_of_eval_ne_zero (Module.Dual.eval (ZMod p) (DigitVector p) u) h.first_diagonal_eval_ne_zero h.integrable_shifted_point_from_base.1 h.eq₂
/-- A finite covector together with a nonzero vector in its kernel can be extended to a biorthogonal pair. -/
theorem exists_second_covector_of_annihilation (hφ : IsFiniteNonzeroCovector p φ) (hu : φ u ≠ 0) (statusFlagWeight : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := exists_biorthogonal_pair_of_indep (pair_independent_of_eval_ne_zero φ hu statusFlagWeight h)
  exact ⟨ψ, hφ, hfr.integrable_shifted_point_from_base, hu, hfr.second_diagonal_eval_ne_zero, h, hfr.eq₂⟩
/-- A second finite covector annihilating the first vector can be completed to a biorthogonal pair with a suitable second vector. -/
theorem exists_second_vector_of_annihilation (hφ : IsFiniteNonzeroCovector p φ) (hu : φ u ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ u = 0) :
    ∃ v, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    exists_biorthogonal_pair_of_dual_indep hφ hψ (pair_independent_of_eval_ne_zero (Module.Dual.eval (ZMod p) (DigitVector p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.second_diagonal_eval_ne_zero, hfr.eq₁, h⟩
/-- A vector and finite covector with nonzero evaluation can be extended to a biorthogonal pair. -/
theorem exists_biorthogonal_extension_of_eval (hφ : IsFiniteNonzeroCovector p φ) (hu : φ u ≠ 0) : ∃ v ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_second_covector_of_annihilation hφ hu (digit_basis_vector_ne_zero n) hn⟩
theorem exists_covector_apply_ne_zero (hφ : IsFiniteNonzeroCovector p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
/-- Every nonzero digit vector can serve as the first vector of a biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_vector (hu : u ≠ 0) : ∃ v φ ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_biorthogonal_extension_of_eval (coordinate_covector_is_finite n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
/-- Every finite nonzero covector can serve as the first covector of a biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_covector (hφ : IsFiniteNonzeroCovector p φ) : ∃ u v ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_covector_apply_ne_zero hφ
  exact ⟨u, exists_biorthogonal_extension_of_eval hφ hu⟩
/-- A finite covector and a nonzero vector it annihilates can be completed to a biorthogonal pair. -/
theorem exists_pair_of_covector_annihilates (hφ : IsFiniteNonzeroCovector p φ) (statusFlagWeight : v ≠ 0) (h : φ v = 0) : ∃ u ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_covector_apply_ne_zero hφ
  exact ⟨u, exists_second_covector_of_annihilation hφ hu statusFlagWeight h⟩
/-- The submodule of covectors vanishing on all sufficiently late basis vectors. -/
def finiteCovectorSubmodule (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (DigitCovector p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h ↦ by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ ↦ rfl
  smul_mem' c _ hφ := hφ.mono fun n h ↦ by rw [LinearMap.smul_apply, h, smul_zero]
theorem exists_translate_dist_sq_eq_two_norm_sq {χ : DigitCovector p} (hχ : χ = 0 ∨ IsFiniteNonzeroCovector p χ) (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsFiniteNonzeroCovector p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h ↦ .of_forall fun n ↦ by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn ↦
      Finsupp.notMem_support_iff.1 fun h ↦ (hM h).not_gt hn)))
  refine ⟨N, fun n hn ↦ ⟨(hN n hn).1, ψ + coordinateCovector p n, ?_⟩⟩
  have h₁ : (ψ + coordinateCovector p n) v ≠ 0 := by simpa [coordinateCovector, (hN n hn).2.2]
  refine ⟨⟨fun h₀ ↦ h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end Shukta.DigitFiltrations.ProjectivePlanePairs
open Filter Topology
open scoped NNReal
namespace Shukta.DigitFiltrations.ProjectivePlanePairs
open MetricCone CompleteCAT0Space
variable {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' : X} {x : ℕ → X}

theorem partial_convolution_mem_parallel_set (o : n ⊞₂ n' = 0) {k} (h : ∀ i < k, FlatLocus n n' (x i)) :
    FlatLocus n n' (partialConvolution x k) := by
  induction k with
  | zero => exact zero_mem_flat_locus n n'
  | succ k ih => exact FlatLocus.box o (ih fun i hi ↦ h i (by omega)) (h k (by omega))

/-- A direction pairs to zero with a partial convolution when each term is parallel to its opposite pair and pairs to zero with it. -/
theorem pairing_partial_convolution_eq_zero (o : n ⊞₂ n' = 0) {k} (h : ∀ i < k, FlatLocus n n' (x i))
    (h0 : ∀ i < k, conePairing n (x i) = 0) : conePairing n (partialConvolution x k) = 0 := by
  induction k with
  | zero => simp [partialConvolution]
  | succ k ih =>
    rw [partialConvolution, FlatLocus.pairing_box_eq_add_of_flat_locus o (partial_convolution_mem_parallel_set o fun i hi ↦ h i (by omega)) (h k (by omega)),
      ih (fun i hi ↦ h i (by omega)) (fun i hi ↦ h0 i (by omega)), h0 k (by omega), add_zero]

/-- An equal-norm sequence of mutually orthogonal terms with compatible opposite directions has squared partial norms linear in the length. -/
theorem partial_convolution_norm_sq_orthogonal {x' : ℕ → X} {r} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, radialNorm (x i) = r)
    (h : ∀ i k, i < k → FlatLocus (x k) (x' k) (x i) ∧ conePairing (x k) (x i) = 0) k :
    radialNorm (partialConvolution x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partialConvolution]
  | succ k ih =>
    rw [partialConvolution, radial_norm_sq_box, ih, hr, cone_pairing_comm, pairing_partial_convolution_eq_zero (o k) (fun i hi ↦ (h i k hi).1)
      fun i hi ↦ (h i k hi).2]
    push_cast; ring

/-- A common parallel translation of all terms translates the partial convolution by the length times that direction. -/
theorem partial_convolution_translate (o : n ⊞₂ n' = 0) (h : ∀ i, FlatLocus n n' (x i)) k :
    partialConvolution (fun i ↦ x i ⊞₂ n) k = partialConvolution x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [partialConvolution]
  | succ k ih =>
    have hb : FlatLocus n n' (partialConvolution x k) := partial_convolution_mem_parallel_set o fun i _ ↦ h i
    rw [partialConvolution, partialConvolution, ih, FlatLocus.box_translate_swap_middle (smul_box_eq_zero_of_box_eq_zero o k) o (hb.flat_locus_smul_directions k) ((h k).flat_locus_smul_directions k) hb
      (h k) ((mem_flat_locus_of_box_eq_zero o).smul k), Nat.cast_succ, ← smul_box_smul_same, one_smul]

theorem sequence_average_smul (c : ℝ≥0) (x : ℕ → X) k :
    inductiveMean (fun i ↦ c • x i) k = c • inductiveMean x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [inductiveMean, ih, MetricCone.smul_geodesic_interpolate c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

/-- With linear squared-norm growth, scaled averages of translated terms converge to the scaled translation direction. -/
theorem tendsto_scaled_translated_average (o : n ⊞₂ n' = 0) (h : ∀ i, FlatLocus n n' (x i)) {C : ℝ}
    (hC : ∀ k, radialNorm (partialConvolution x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (inductiveMean fun i ↦ c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (inductiveMean (fun i ↦ x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [inductive_mean_eq_smul_iterated_box, ← partial_convolution_eq_finite_box, partial_convolution_translate o h, smul_box_distrib, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← box_zero_left n]
    rw [FlatLocus.dist_box_le_sum_dist o ((partial_convolution_mem_parallel_set o fun i _ ↦ h i).smul _) (zero_mem_flat_locus n n'), ← radialNorm, radial_norm_smul,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (radial_norm_nonneg _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (inductiveMean fun i ↦ x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((continuous_cone_smul.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k ↦ (sequence_average_smul c _ k).symm

end Shukta.DigitFiltrations.ProjectivePlanePairs
end
end
