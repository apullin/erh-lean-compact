module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Monoid.Prod
public import TensorRestriction.Combinatorics.SortingNetworks
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Real.Cardinality
public import TensorRestriction.Spectral.ValuationFoundations

/-! Develops weighted coefficient factorizations and proves that the tensor distance spectrum admits geodesic extensions and satisfies four-cycle bounds. -/

section
@[expose] public section
local notation:max "cf% " m:max p:max => AddMonoidAlgebra.coeff (p : MvPolynomial _ _) m
namespace LiftedFiltration
open Finset MvPolynomial
open scoped Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {R C G K : Type} [CommRing R] [Fintype C] [AddCommMonoid G] [Field K]
/-- Converts an exponent function on a finite type into a finitely supported exponent vector. -/
def finiteExponentVector (J : C → ℕ) := Finsupp.equivFunOnFinite.symm J
@[simp] lemma finite_exponent_vector_apply (J : C → ℕ) (c) : finiteExponentVector J c = J c := rfl
def windowLogLinearForm (v : C → R) := ∑ c, monomial (Finsupp.single c 1) (v c)
/-- Extracts a multivariate coefficient from a product of powers of the linear forms given by matrix rows. -/
def matrixPowerProductCoeff (M : C → C → R) (I J : C → ℕ) := cf% (finiteExponentVector J) (∏ c, windowLogLinearForm (M c) ^ I c)

lemma matrixPowerProductCoeff.rel {ρ : G → R → R → Prop} (h0 : ∀ d, ρ d 0 0) (h1 : ρ 0 1 1)
    (ha : ∀ d p p' q q', ρ d p p' → ρ d q q' → ρ d (p + q) (p' + q'))
    (hm : ∀ d e p p' q q', ρ d p p' → ρ e q q' → ρ (d + e) (p * q) (p' * q')) (u w : C → G)
        {M M' : C → C → R}
    (h : ∀ c c', ρ (u c + w c') (M c c') (M' c c')) (I J) :
    ρ (∑ c, I c • u c + ∑ c, J c • w c) (matrixPowerProductCoeff M I J) (matrixPowerProductCoeff M' I J) := by
  have hs {ι} {s : Finset ι} {d} {f g : ι → R} (hf : ∀ i ∈ s, ρ d (f i) (g i)) :
      ρ d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    induction s using cons_induction <;> simp_all
  let Q d (p p' : MvPolynomial C R) :=
    ∀ K : C →₀ ℕ, ρ (d + ∑ c, K c • w c) cf% K p cf% K p'
  have one : Q 0 1 1 := by
    intro
    rw [coeff_one]; split_ifs <;> subst_vars <;> simp_all
  have mul {d e p p' q q'} (hp : Q d p p') (hq : Q e q q') : Q (d + e) (p * q) (p' * q') := by
    intro
    simp only [coeff_mul]
    exact hs fun x hx ↦ by
      convert hm _ _ _ _ _ _ (hp x.1) (hq x.2) using 1
      simp [← mem_antidiagonal.1 hx, add_smul, sum_add_distrib, add_add_add_comm]
  have pw {d p p'} (hp : Q d p p') k : Q (k • d) (p ^ k) (p' ^ k) :=
    k.rec (by simpa using one) fun k ih ↦ by simpa [pow_succ, succ_nsmul] using mul ih hp
  have hl c : Q (u c) (windowLogLinearForm (M c)) (windowLogLinearForm (M' c)) := by
    intro
    simp [windowLogLinearForm]
    exact hs fun c' _ ↦ by split_ifs <;> subst_vars <;> simp_all [Finsupp.single_apply]
  have hp s : Q (∑ c ∈ s, I c • u c) (∏ c ∈ s, windowLogLinearForm (M c) ^ I c)
      (∏ c ∈ s, windowLogLinearForm (M' c) ^ I c) := by
    induction s using cons_induction
    · simpa using one
    · simp [*]
  exact hp univ (finiteExponentVector J)
lemma rename_linear_form_eq_sum {E : Type} (e : C → E) (v : C → R) :
    rename e (windowLogLinearForm v) = ∑ c, monomial (Finsupp.single (e c) 1) (v c) := by
  simp [windowLogLinearForm, rename_monomial]
/-- Reindexes the coordinates of the relevant matrix, tensor, or valuation data. -/
lemma matrixPowerProductCoeff.reindexCoordinates (e : C ≃ C) (M : C → C → R) (I J) :
    matrixPowerProductCoeff (fun c c' ↦ M (e c) (e c')) (I ∘ e) (J ∘ e) = matrixPowerProductCoeff M I J := by
  unfold matrixPowerProductCoeff
  convert coeff_rename_mapDomain _ e.symm.injective _ _ using 3
  · rw [map_prod]
    exact Fintype.prod_equiv e _ _ fun c ↦ by
      rw [map_pow, rename_linear_form_eq_sum, ← e.sum_comp]
      simp [windowLogLinearForm]
  · ext; simp
lemma matrixPowerProductCoeff.reindexShuktaSubspace [DecidableEq C] (e : C ≃ C) (I J) : matrixPowerProductCoeff (fun c c' ↦ if c' = e c then
    (1:R) else 0) I J = if I = J ∘ e then 1 else 0 := by
  simp only [matrixPowerProductCoeff, windowLogLinearForm, apply_ite (monomial _), monomial_zero, sum_ite_eq', mem_univ,
    ite_true, monomial_pow, one_pow, ← monomial_sum_one, coeff_monomial, ← e.comp_symm_eq J I]
  congr 1
  simp [Finsupp.ext_iff, Finsupp.single_apply, Finsupp.finsetSum_apply, ← e.eq_symm_apply, funext_iff]
lemma coeff_mul_disjoint_renames (J : Bool × C → ℕ) (p q : MvPolynomial C R) :
    cf% (finiteExponentVector J) (rename (false, ·) p * rename (true, ·) q) =
      cf% (finiteExponentVector fun c ↦ J (false, c)) p * cf% (finiteExponentVector fun c ↦ J (true, c)) q := by
  induction p using MvPolynomial.induction_on' with
  | add => simp_all [add_mul]
  | monomial =>
    induction q using MvPolynomial.induction_on' <;>
      simp_all [mul_add, rename_monomial, Finsupp.ext_iff, Finsupp.mapDomain_of_notMem_range,
        Prod.mk_right_injective, ← ite_and, and_comm]

def wt {n} (S : Fin n → ℕ) := ∑ r, S r * (2 * r + 1)
/-- Enumerates exponent functions whose coordinates are at most the stated bound. -/
def boundedExponentProfiles {n : ℕ} (m : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ ↦ range (m + 1)
lemma mem_bounded_profiles_of_weight_le {n m} {S : Fin n → ℕ} (h : wt S ≤ m) : S ∈ boundedExponentProfiles m := by
  simp [boundedExponentProfiles]
  intro r
  nlinarith [(single_le_sum (by simp) (mem_univ r)).trans h]
/-- Enumerates pairs of exponent profiles whose combined odd-weighted degree is at most the budget. -/
def weightedExponentPairs (n j : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := {p ∈ boundedExponentProfiles j ×ˢ boundedExponentProfiles j | wt p.1 + wt p.2 ≤ j}
/-- Factors a coefficient of the two-block matrix kernel through bounded cross-block exponent profiles. -/
lemma coeff_block_matrix_has_factorization {n : ℕ} (N : C → C → K[X]) (A B : C → Fin n → K[X]) j :
    ∃ α β : (C → ℕ) → (C → ℕ) → weightedExponentPairs n j × Fin (j + 1) → K, ∀ I J : Bool × C → ℕ,
    (matrixPowerProductCoeff (fun c c' : Bool × C ↦ if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X ^
             (2 * r.1 + 1) * B c'.2 r)
      I J).coeff j = ∑ i, α (fun c ↦ I (false, c)) (fun c ↦ J (false, c)) i *
        β (fun c ↦ I (true, c)) (fun c ↦ J (true, c)) i := by
  open Fintype in
  let M (c c' : Bool × C) := if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X ^ (2 * r.1 + 1) * B c'.2 r
  let F (I : C → ℕ) := ∏ c,
    (MvPolynomial.C (windowLogLinearForm (N c)) + ∑ r, MvPolynomial.C (MvPolynomial.C (A c r)) * X r) ^ I c
  let u (S : Fin n → ℕ) := ∏ r, windowLogLinearForm (B · r) ^ S r
  let e : (Fin n →₀ ℕ) ≃ _ := Finsupp.equivFunOnFinite
  let Φ I J S S' := cf% (finiteExponentVector J) (cf% (e.symm S) (F I) * u S')
  let ψ s := eval₂Hom (rename (s, ·)).toRingHom fun r ↦
      MvPolynomial.C (Polynomial.X ^ (2 * r.1 + 1)) * rename (!s, ·) (windowLogLinearForm (B · r))
  have side s I' : ∏ c, windowLogLinearForm (M (s, c)) ^ I' c = ψ s (F I') := by
    simp only [F, map_prod, map_pow]
    congr! 2 with c
    cases s <;> simp [ψ, M, windowLogLinearForm, sum_prod_type, rename_monomial,
      mul_sum, ← C_mul_monomial, mul_assoc] <;> rw [sum_comm] <;> ac_rfl
  have hψ s p : ψ s p = ∑ d ∈ p.support,
      MvPolynomial.C (Polynomial.X ^ wt (e d)) * (rename (s, ·) cf% d p * rename (!s, ·) (u (e d))) := by
    simp [ψ, eval₂_eq', e, u, wt, mul_pow, prod_mul_distrib, ← pow_mul', prod_pow_eq_pow_sum,
      mul_left_comm]
  refine ⟨fun I J ⟨⟨⟨S, S'⟩, _⟩, k⟩ ↦ (.X ^ (wt S + wt S') * Φ I J S S').coeff k,
    fun I J ⟨⟨⟨S, S'⟩, _⟩, k⟩ ↦ (Φ I J S' S).coeff (j - k), fun I J ↦ ?_⟩
  let b s (f : Bool × C → ℕ) c := f (s, c)
  let G S S' := (.X ^ (wt S + wt S') *
    Φ (b false I) (b false J) S S' *
    Φ (b true I) (b true J) S' S).coeff j
  calc _ = ∑ S ∈ (F (b false I)).support.map e.toEmbedding,
        ∑ S' ∈ (F (b true I)).support.map e.toEmbedding, G S S' := by
        rw [matrixPowerProductCoeff, prod_prod_type, prod_bool, side, side, mul_comm]
        simp only [b, hψ, Finset.sum_mul_sum, coeff_sum, Polynomial.finsetSum_coeff, sum_map]
        congr! 2
        simp only [b, G, Φ, mul_assoc, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        rw [← coeff_mul_disjoint_renames, ← coeff_C_mul]
        simp [pow_add]
        ring_nf
    _ = ∑ p ∈ weightedExponentPairs n j, G p.1 p.2 := by
        rw [← sum_product']
        refine sum_congr_of_eq_on_inter (fun p _ hp ↦ ?_) (fun p _ hp ↦ ?_) fun _ _ _ ↦ rfl
        · simp [G, mul_assoc, Polynomial.coeff_X_pow_mul']
          grind [weightedExponentPairs, mem_bounded_profiles_of_weight_le]
        · simp only [mem_product, mem_map_equiv, not_and_or, notMem_support_iff] at hp
          rcases hp with h | h <;> simp [G, Φ, h]
    _ = _ := by
        rw [sum_prod_type, ← sum_coe_sort]
        simp only [b, G, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

def H : ℕ → ℕ → K[X]
  | _, 0 => 0
  | 0, b + 1 => (if b = 0 then 1 else 0) - .X ^ 2 * H 0 b
  | r + 1, b + 1 => H r (b + 1) + H r b - .X ^ 2 * H (r + 1) b
lemma recurrence_poly_coefficient_identity r b : (H (K := K) r (b + 1)).natDegree ≤ 2 * b := by
  induction r generalizing b <;> induction b <;> rw [H] <;> try compute_degree; grind
  · simp [H]
  next ihr => simpa [H] using ihr 0
/-- The truncated polynomial kernel expansion agrees with the diagonal kernel modulo the specified power of the indeterminate. -/
lemma diagonal_kernel_sub_expansion_dvd n a b : (.X : K[X]) ^ n ∣ (if a = b then .X ^ (2 * a + 1) else 0) -
    ∑ r ∈ range n, (1 - .X ^ 2) * H r (a + 1) * .X ^ (2 * r + 1) * H r (b + 1) := by
  let S n a b : K[X] := ∑ r ∈ range n, (1 - .X ^ 2) * H r a * .X ^ (2 * r + 1) * H r b
  let P n a : K[X] := H n (a + 1) + .X ^ 2 * H n a
  have T n a b : S n (a + 1) (b + 1) = .X ^ 2 * S n a b -
      .X ^ (2 * n + 1) * P n a * P n b + if a + b = 0 then .X else 0 := by
    induction n
    · cases a <;> cases b <;> simp [P, H, S]
    next n ih => simp only [P, S, sum_range_succ, H] at *; linear_combination ih
  have hd (p q : K[X]) : .X ^ n ∣ .X ^ (2 * n + 1) * p * q := by apply_rules [dvd_mul_of_dvd_left, pow_dvd_pow]; omega
  change _ ∣ _ - S n _ _
  induction a generalizing b <;> cases b <;> rw [T]
  any_goals simp [H, hd, S]
  next a ih b =>
    convert dvd_add ((ih b).mul_left (.X ^ 2)) (hd (P n (a + 1)) (P n (b + 1)))
    split_ifs <;> first | omega | ring
def inducedValuation (n m l : ℕ) : Finset (Fin n → ℕ) := {S ∈ boundedExponentProfiles m | wt S = m ∧ ∑ r, S r = l}
/-- Factors a kernel through pairs of exponent profiles satisfying a weighted budget and a polynomial coefficient index. -/
def HasWeightedCoefficientFactorization {X : Type} (j : ℕ) (T : X → X → K) :=
  ∃ (n : ℕ) (α β : X → weightedExponentPairs n j × Fin (j + 1) → K), ∀ x y, T x y = ∑ i, α x i * β y i
open Function in
theorem endpointFactorization (K : Type) [Field K] (n m l n' m' l' : ℕ) : ∃ Ψ : ℕ →
    (inducedValuation n m l × inducedValuation n m l) × inducedValuation n' m' l' × inducedValuation n' m' l' →
    (inducedValuation n m l × inducedValuation n m l) × inducedValuation n' m' l' × inducedValuation n' m' l' → K,
    (∀ x y, ∑ j ∈ range (4 * (m + m') + 1), Ψ j x y = if x = y then 1 else 0) ∧ ∀ j ≤ 4 * (m + m'),
    HasWeightedCoefficientFactorization j (Ψ j) ∧ HasWeightedCoefficientFactorization (4 * (m + m') - j) fun x y : _ × _ ↦ Ψ j (x.1, y.2) (y.1, x.2) := by
  open Polynomial Fintype in
  let D := Fin n ⊕ Fin n'
  let d := 4 * (m + m')
  let u : D → ℕ := Sum.elim (2 * · + 1) (2 * · + 2)
  let w : D → ℕ := Sum.elim (2 * · + 1) (2 * ·)

  let P : D → D → K[X] :=
    Sum.elim (fun a ↦ Sum.elim (fun a' ↦ if a = a' then .X ^ (2 * a.1 + 1) else 0)
        fun b ↦ .X ^ (2 * a.1 + 1) * H a (b + 1))
      fun b ↦ Sum.elim
        (fun a ↦ (1 - .X ^ 2) * H a (b + 1) * .X ^ (2 * a.1 + 1))
        fun b' ↦ if b = b' then .X ^ (2 * b.1 + 1) else 0

  have fd : ∀ p q, (P p q).natDegree ≤ u p + w q := by
    rintro (a | b) (a | b) <;> dsimp [P, u, w] <;>
      (try have := recurrence_poly_coefficient_identity (K := K) a b) <;>
      (try split_ifs) <;> compute_degree <;> omega
  let N (p q : D) := if p.isRight = q.isRight then 0 else (P p q).reflect (u p + w q)
  let M (c c' : Bool × D) := if c.1 = c'.1 then N c.2 c'.2 else P c.2 c'.2
  have ch (j : ℕ) : ∃ (k : ℕ) (α β : _ → _ → weightedExponentPairs k j × Fin (j + 1) → K),
      ∀ I J, (matrixPowerProductCoeff M I J).coeff j = ∑ i, α (I ∘ (false, ·)) (J ∘ (false, ·)) i * β (I ∘ (true, ·)) (J ∘ (true, ·)) i := by
    let k := n + (j + 1)
    let T (b : Fin n') (r : Fin k) : K[X] := H r (b + 1)
    let A a (r : Fin k) : K[X] := if r = Fin.castAdd _ a then 1 else 0
    obtain ⟨α, β, h⟩ := coeff_block_matrix_has_factorization N (Sum.elim A fun b r ↦
      (1 - .X ^ 2) * T b r) (Sum.elim A T) j
    refine ⟨_, α, β, fun I J ↦ ?_⟩
    simp only [comp_def, ← h]
    rw [← sub_eq_zero, ← Polynomial.coeff_sub]
    refine X_pow_dvd_iff.1 (matrixPowerProductCoeff.rel
      (ρ := fun (_ : ℕ) p q ↦ (.X : K[X]) ^ k ∣ p - q)
      (by simp) (by simp) (fun _ _ _ _ _ hp hq ↦ by simpa [sub_add_sub_comm] using dvd_add hp hq)
      (fun _ _ _ p' q _ hp hq ↦ by convert dvd_add (hp.mul_right q) (hq.mul_left p'); ring)
      0 0 ?_ I J) _ (by omega)
    rintro ⟨_ | _, a | b⟩ ⟨_ | _, a' | b'⟩ <;> simp [M, P, A, T, k] <;>
      first | simpa only [sum_range, Fin.ext_iff] using diagonal_kernel_sub_expansion_dvd k b b' | split_ifs <;> subst_vars <;> simp_all

  let I t (x y : (inducedValuation n m l × inducedValuation n m l) × inducedValuation n' m' l' × inducedValuation n' m' l')
      (c : Bool × D) :=
    let z := cond c.1 y x
    let b := c.1 == t
    Sum.elim (cond b z.1.1.1 z.1.2.1) (cond b z.2.1.1 z.2.2.1) c.2
  have hc {n m l} (x : inducedValuation n m l) := (mem_filter.1 x.2).2
  simp only [wt] at hc
  let e := Involutive.toPerm (fun c : Bool × D ↦ (xor c.1 c.2.isRight, c.2)) fun c ↦ by simp

  let F x y := matrixPowerProductCoeff M (I false x y) (I true x y)
  have hLiftFlat x y : (F x y).natDegree ≤ d ∧
      (F x y).reflect d = matrixPowerProductCoeff M (I false x y ∘ e) (I true x y ∘ e) := by
    have hr p q := natDegree_reflect_le.trans (max_le le_rfl (fd p q))
    have hk : ∀ p q, p.isRight = q.isRight → (P p q).reflect (u p + w q) = P p q := by
      rintro (a | b) (a' | b') <;> simp [P, u, w] <;> split_ifs <;> simp_all
      congr 1; omega
    have := matrixPowerProductCoeff.rel (ρ := fun d (p q : K[X]) ↦ p.natDegree ≤ d ∧ p.reflect d = q)
      (by simp) (by simp)
      (by rintro _ _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩; exact ⟨natDegree_add_le_of_degree_le h k, reflect_add ..⟩)
      (by rintro _ _ _ _ _ _ ⟨h, rfl⟩ ⟨k, rfl⟩; exact ⟨natDegree_mul_le_of_le h k, reflect_mul _ _ h k⟩)
      (u ·.2) (w ·.2) (M := M) (M' := fun c c' ↦ M (e c) (e c')) (by
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;>
          simp [M, N, e, Involutive.toPerm, fd, hr] <;> exact hk _ _ rfl)
      (I false x y) (I true x y)
    rw [← matrixPowerProductCoeff.reindexCoordinates e M (_ ∘ e)]
    convert this using 3
    any_goals ext; simp [e, Involutive.toPerm]
    all_goals
      have := hc x.2.1; have := hc x.2.2; have := hc y.2.1; have := hc y.2.2
      simp [D, sum_prod_type, I, u, w, (hc _).1]
      simp only [mul_add, sum_add_distrib, ← sum_mul, d] at *; omega
  let L {T} (a : (D → ℕ) → _ → T) g (b : Bool) x :=
    a (I false x x ∘ g ∘ (b, ·)) (I true x x ∘ g ∘ (b, ·))
  refine ⟨fun j x y ↦ (F x y).coeff j, ?_, fun j hj ↦ ⟨?_, ?_⟩⟩
  · intro x y
    let f := (Bool.involutive_not.toPerm _).prodCongr (.refl D)
    have := (matrixPowerProductCoeff.rel (ρ := fun (d : ℤ) (p q : K[X]) ↦ (d < 0 → p.eval 1 = 0 ∧ q.eval 1 = 0) ∧
      (d = 0 → p.eval 1 = q.eval 1)) (by simp) (by simp) (by simp +contextual)
      (by intro d; rcases lt_trichotomy d 0 with h | h | h <;> grind [Polynomial.eval_mul])
      (fun c ↦ cond c.2.isRight (-1) 0) (fun c ↦ cond c.2.isRight 1 0) (M := M)
      (M' := fun c c' ↦ if c' = f c then 1 else 0) (by
        have := invertibleOne (α := K)
        have h1 p q := (eval₂_reflect_eq_zero_iff (.id K) 1 _ _
          (fd (.inr p) (.inl q))).2 (by simp [P])
        simp only [invOf_one', Polynomial.eval₂_id] at h1
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [D, M, N, f, Involutive.toPerm, h1] <;>
          simp [P, eq_comm, apply_ite (Polynomial.eval (1 : K))])
      (I false x y) (I true x y)).2 (by simp [D, sum_prod_type, I, ← Nat.cast_sum, (hc _).2])
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hLiftFlat x y).1), matrixPowerProductCoeff.reindexShuktaSubspace,
      apply_ite (Polynomial.eval 1)] at this
    simp only [one_pow, mul_one, Polynomial.eval_one, Polynomial.eval_zero] at this
    rw [this]; congr 1
    refine propext ⟨fun h ↦ ?_, by rintro rfl; ext ⟨_ | _, _⟩ <;> rfl⟩
    ext c
    exacts [congrFun h (false, .inl c), congrFun h.symm (true, .inl c),
      congrFun h (false, .inr c), congrFun h.symm (true, .inr c)]
  · obtain ⟨k, α, β, h⟩ := ch j
    exact ⟨k, L α id false, L β id true, fun x y ↦ h ..⟩
  · obtain ⟨k, α, β, h⟩ := ch (d - j)
    refine ⟨k, L α e false, L β e true, fun x y ↦ ?_⟩
    let g t := I t (x.1, y.2) (y.1, x.2) ∘ e
    have := h (g false) (g true)
    rw [← (hLiftFlat ..).2, coeff_reflect, revAt_le (Nat.sub_le ..), Nat.sub_sub_self hj] at this
    refine this.trans (sum_congr rfl fun i _ ↦ ?_)
    congr 2 <;> ext (c | c) <;> rfl
end
end LiftedFiltration
end
@[expose] public section

namespace LiftedFiltration.M
open Filter Topology Set

/-- Requires the two distances to a point on a segment to be the prescribed fractions of the endpoint distance. -/
def IsProportionalSegmentPoint {Y : Type} (d : Y → Y → ℝ) (x y : Y) r c :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

/-- Collects pseudometric, closure, comparison, and geodesic extension properties for a class of distances. -/
structure GeodesicDistanceAxioms (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  upperTriangularBound : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b ↦ d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b ↦ s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i ↦ e i a b) F (𝓝 (d a b))) → S Y d
  rootDatumWeylElement : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, IsProportionalSegmentPoint d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S} (I : GeodesicDistanceAxioms S) {Y : Type} {d : Y → Y → ℝ}
include I

lemma GeodesicDistanceAxioms.nonneg (h : S Y d) (x y) : 0 ≤ d x y := by
  linarith [I.upperTriangularBound h x y x, I.self h x, I.comm h x y]

open Nat in
/-- For matching internal lengths along two geodesic segments, bounds twice the distance between their initial points by the two cross distances. -/
lemma GeodesicDistanceAxioms.segment_push_distance_le (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') :
    2 * d b e ≤ d b' e + d b e' := by
  have cm := I.comm h
  wlog hl : d b' e ≤ d b e' generalizing b b' e e'
  · simpa [cm, add_comm] using this h2 h1 h3.symm $ by simpa [cm] using le_of_not_ge hl
  by_contra! hc
  have tr := I.upperTriangularBound h
  have hd : 0 < 2 * d b b' := by linarith [tr b b' e]
  rcases I.rootDatumWeylElement h a c b b' e e' with ⟨K, k⟩
  rcases exists_lt_nsmul (sub_pos.mpr hc) (2 * (K + d b b')) with ⟨m, hm⟩
  rw [nsmul_eq_mul] at hm
  let v := m * (d b e' - d b' e) / (2 * d b b')
  have hv : v ≤ m := (div_le_iff₀ hd).2 $
    mul_le_mul_of_nonneg_left (by linarith [tr b b' e', tr b' e e']) m.cast_nonneg
  rcases k m _ $ floor_le_of_le hv with ⟨l, h⟩
  rw [h1, h2, ← h3] at h
  have p := (le_div_iff₀ hd).1 $ floor_le $ show 0 ≤ v by positivity
  have q := (div_lt_iff₀ hd).1 $ lt_floor_add_one v
  rcases le_max_iff.1 (sub_le_iff_le_add'.2 h) with _ | _ <;> linarith

open Nat in
lemma GeodesicDistanceAxioms.unique_up_to_zero_distance (h : S Y d) {x y r c c'} (h1 : IsProportionalSegmentPoint d x y r c)
    (h2 : IsProportionalSegmentPoint d x y r c') : d c c' = 0 := by
  by_contra hn
  let R := (1 - r) * d x y
  rcases exists_nat_gt (2 * R ^ 2 / d c c' ^ 2) with ⟨M, H⟩
  have hM := lt_of_le_of_lt (by positivity) H
  rw [div_lt_iff₀ (sq_pos_of_ne_zero hn)] at H
  let q := R / M
  have hq : M * q = R := mul_div_cancel₀ _ hM.ne'
  rcases I.sat h with ⟨Z, D, i, m, hD, hi, hm, hl, -⟩
  have tri := I.upperTriangularBound hD
  have cm := I.comm hD
  let A := i x
  let B := i y
  let p z (j : ℕ) := m y z (j / M)
  have unit {j} (hj : j ≤ M) : j / (M : ℝ) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one hM).2 $ cast_le.2 hj⟩
  have pt {z j} (hz : IsProportionalSegmentPoint d x y r z) (hj : j ≤ M) :
      D (p z j) B = j * q ∧ D (p z j) (i z) = R - j * q := by
    rcases hm y z _ (unit hj) with ⟨u, v⟩
    rw [hi, I.comm h y, hz.2] at u v
    simp [p, q, R, B, cm _ (i y), u, v]
    grind
  have step {z j} (hz : IsProportionalSegmentPoint d x y r z) (hj : j + 1 ≤ M) :
      let a := p z (j + 1)
      let b := p z j
      D A a + D a b + D b B = D A B ∧ D a b = q := by
    intro a b
    have h0 := le_of_succ_le hj
    have u := hl y z _ (unit hj) _ $ unit h0
    rw [I.comm h, hz.2, ← sub_div, cast_add_one, add_sub_cancel_left, abs_of_pos (by positivity),
      one_div, inv_mul_eq_div, ← cast_add_one] at u
    have v := tri A (i z) a
    erw [hi, hz.1, cm (i z), (pt hz hj).2, cast_add_one] at v
    constructor <;> linarith [(pt hz h0).1, hi x y, tri A a B, tri a b B]
  -- Bound the squared distance by induction on both grid indices.
  have chain a b : a ≤ M → b ≤ M →
      D (p c a) (p c' b) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
    induction a, b using pincerRecursion <;> intro ha hb
    case H a b ia ib =>
      rcases step h1 ha with ⟨s, g⟩
      rcases step h2 hb with ⟨t, k⟩
      have v := I.segment_push_distance_le hD s t $ g.trans k.symm
      have w := (pow_le_pow_left₀ (mul_nonneg zero_le_two $ I.nonneg hD ..) v 2).trans add_sq_le
      push_cast at ia ib ⊢
      linarith [ia (by omega) hb, ib ha (by omega)]
    all_goals
      refine (pow_le_pow_left₀ (I.nonneg hD ..) (tri _ B _) 2).trans ?_
      rw [(pt h1 ha).1, cm B, (pt h2 hb).1]
      ring_nf
      simp
      positivity
  have e := tri (i c) (p c M) (i c')
  rw [hi, cm (i c), (pt h1 le_rfl).2] at e
  have b := le_trans (pow_le_pow_left₀ (I.nonneg h c c') (by
    linarith [(pt h2 (le_refl M)).2, tri (p c M) (p c' M) (i c')]) 2) (chain M M le_rfl le_rfl)
  rw [← hq] at H
  linarith [mul_le_mul_of_nonneg_right b hM.le]

lemma GeodesicDistanceAxioms.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : IsProportionalSegmentPoint d x y r c)
    (h2 : IsProportionalSegmentPoint d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  rcases I.sat h with ⟨Z, D, i, m, hD, hi, hm, -, hc⟩
  have tr {a b c} (hd : IsProportionalSegmentPoint d a b r c) (z) : D (i c) z ≤ D z (m a b r) := by
    have h0 := I.unique_up_to_zero_distance hD (c' := i c) (hm a b r hr) $ by simpa [IsProportionalSegmentPoint, hi] using hd
    linarith [I.upperTriangularBound hD z (m a b r) (i c), I.comm hD z (i c)]
  rw [← hi]
  exact le_trans (tr h1 _) $ le_trans (tr h2 _) $ hc _ _ _ _ _ hr

lemma GeodesicDistanceAxioms.self_proportional_segment_point (h : S Y d) (x r) : IsProportionalSegmentPoint d x x r x := by
  simp [IsProportionalSegmentPoint, I.self h]

omit I in
lemma realUltralimit {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i ↦ f i t) U (𝓝 (g t)) := by
  choose C hC using h
  choose g _ hg using fun t ↦ isCompact_Icc.ultrafilter_le_nhds
    (U.map fun i ↦ f i t) $ le_principal_iff.mpr $ (hC t).mono fun _ h ↦ abs_le.mp h
  exact ⟨g, hg⟩

end LiftedFiltration.M

namespace LiftedFiltration.M
open Filter Topology Set
variable {S} (I : GeodesicDistanceAxioms S) {Y : Type} {d : Y → Y → ℝ}

/-- Specifies the data for a parameterized geodesic, including preservation of distances on the parameter interval. -/
def IsGeodesicParameterization (d : Y → Y → ℝ) (γ : ℝ → Y) :=
  ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
/-- Represents a real function as distance from a fixed point along a unit-speed geodesic in the distance class. -/
def IsGeodesicDistanceProfile (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ IsGeodesicParameterization d γ ∧ ∀ s, L s = d (γ s) A
/-- In the metric construction, this specifies a positively homogeneous plane model normalized along the first coordinate. -/
def IsNormalizedCoordinateModel (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) :=
  S (ℝ × ℝ) (fun u v ↦ N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma IsGeodesicParameterization.div_reindex_of_pos {γ} (h : IsGeodesicParameterization d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : IsProportionalSegmentPoint d (γ s) (γ t) r (γ u) := by
  have hn := sub_nonneg.mpr hr.2
  subst u
  have ha := convex_Icc _ _ hs ht hn hr.1 $ sub_add_cancel ..
  have eq {a} (h : 0 ≤ a) := (abs_mul a (s - t)).trans $ by rw [abs_of_nonneg h]
  erw [IsProportionalSegmentPoint, h _ hs _ ha, h _ ha _ ht, h _ hs _ ht, ← eq hr.1, ← eq hn]
  ring_nf
  trivial
include I

lemma IsGeodesicDistanceProfile.nonexpansive {L} (h : IsGeodesicDistanceProfile S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) :
    L s ≤ L t + |s - t| := by
  rcases h with ⟨Y, d, A, g, hY, hg, hL⟩
  rw [hL, hL, ← hg s hs t ht, add_comm]
  exact I.upperTriangularBound hY ..
lemma IsGeodesicDistanceProfile.convex_distance_profile {L} (h : IsGeodesicDistanceProfile S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  rcases h with ⟨Y, d, A, g, hd, hg, l⟩
  refine ⟨convex_Icc .., fun s hs t ht a b ha hb e ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  simp [l]
  exact I.conv hd ⟨hb, by linarith⟩ (hg.div_reindex_of_pos hs ht ⟨hb, by linarith⟩ rfl) $ I.self_proportional_segment_point hd A b

lemma IsGeodesicDistanceProfile.exists_right_distance_slope {L} (h : IsGeodesicDistanceProfile S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e ↦ (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have hd := (h.convex_distance_profile I).hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) $
    by simp [interior_Icc]
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  exact ⟨_, fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hs
    · simp
    simpa [slope_def_field, mul_comm s, div_mul_eq_div_div, hs.ne'] using
      (hd.comp $ tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero hs).ge).mul_const s⟩

/-- Embeds the original space isometrically into an extension closed under segment interpolation through a prescribed number of stages. -/
lemma GeodesicDistanceAxioms.exists_finite_geodesic_extension (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop),
    S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ IsProportionalSegmentPoint e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ ↦ True, h, by simp⟩
  | succ n ih =>
    rcases ih with ⟨Z, e, i, P, hZ, hi, h0, hs, hk⟩
    rcases I.sat hZ with ⟨W, D, j, m, hW, hj, hm, -⟩
    refine ⟨W, D, j ∘ i, fun k z ↦ k < n + 1 → ∃ x, P k x ∧ j x = z, hW,
      by grind, by grind, by grind, fun k l x y r hx hy hr ↦ ?_⟩
    rcases hx l with ⟨a, p, rfl⟩
    rcases hy l with ⟨b, q, rfl⟩
    by_cases h : k < n
    · rcases hk k h a b r p q hr with ⟨c, u, v⟩
      exact ⟨j c, by grind [IsProportionalSegmentPoint]⟩
    exact ⟨_, by omega, hm a b r hr⟩

def EncodedInteraction (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma EncodedInteraction.ofSubspaceFamily (h : S Y d) {o z z'} (hz : EncodedInteraction d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : EncodedInteraction d o z' := by
  rcases hz with ⟨C, hC⟩
  refine ⟨C + c + 1, ?_⟩
  filter_upwards [hC, H, hg.eventually (ge_mem_nhds (lt_add_one c)), self_mem_nhdsWithin]
    with e h1 h2 h3 h4
  linarith [I.upperTriangularBound h o (z e) (z' e), mul_le_mul_of_nonneg_left h3 $ le_of_lt h4]

lemma GeodesicDistanceAxioms.specialFiberDigitFiltration (h : S Y d) (o : Y) : ∃ w : {z // EncodedInteraction d o z} → {z // EncodedInteraction d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) →
        w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  let C := {z // EncodedInteraction d o z}
  have hu : (U : Filter ℝ) ≤ _ := Ultrafilter.of_le _
  have pos : ∀ᶠ e : ℝ in U, 0 < e := hu self_mem_nhdsWithin
  rcases realUltralimit U (fun e (p : C × C) ↦ e⁻¹ * d (p.1.1 e) (p.2.1 e)) $ by
    rintro ⟨⟨x, a, p⟩, ⟨y, b, q⟩⟩
    refine ⟨a + b, ?_⟩
    filter_upwards [hu p, hu q, pos] with e f g he
    rw [abs_of_nonneg (mul_nonneg (by positivity) $ I.nonneg h ..), inv_mul_le_iff₀ he]
    linarith [I.upperTriangularBound h (x e) o (y e), I.comm h (x e) o] with ⟨g, hg⟩
  refine ⟨Function.curry g, ?_, fun a b f c l H ↦ ?_, fun a b f c l H ↦ ?_,
    fun a b x y H ↦ ⟨?_, fun r E ↦ ?_⟩⟩
  · exact I.lim _ _
      (fun e ↦ I.scale (I.pull h fun x : C ↦ x.1 e) (if 0 < e then e⁻¹ else 1) $ by split <;> positivity)
      fun x y ↦ (hg _).congr' $ pos.mono fun e he ↦ by simp [he]
  · apply le_of_tendsto_of_tendsto (hg _) (l.mono_left hu)
    filter_upwards [hu H, pos] with e h p using (inv_mul_le_iff₀ p).2 h
  · apply le_of_tendsto_of_tendsto (l.mono_left hu) (hg _)
    filter_upwards [hu H, pos] with e h p using (le_inv_mul_iff₀ p).2 h
  · apply le_of_tendsto_of_tendsto (hg _) (hg _)
    filter_upwards [hu H, pos] with e h p using mul_le_mul_of_nonneg_left h $ by positivity
  · apply tendsto_nhds_unique_of_eventuallyEq (hg _) ((hg _).const_mul r)
    filter_upwards [hu E] with e h
    rw [h, mul_left_comm]

open EventuallyEq in
lemma IsGeodesicDistanceProfile.cat0_four_point_bound {L} (hL : IsGeodesicDistanceProfile S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, IsProportionalSegmentPoint w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  rcases hL.exists_right_distance_slope I with ⟨b, db⟩
  have lip := @IsGeodesicDistanceProfile.nonexpansive _ I _ hL
  rcases hL with ⟨Y, d, A, g, hd, hg, hl⟩
  rcases I.exists_finite_geodesic_extension hd 3 with ⟨Z, D, i, P, hD, hi, init, inc, sat⟩
  have : Nonempty Z := ⟨i A⟩
  choose! m hm using sat
  let f := i ∘ g
  let B := i A
  have line : IsGeodesicParameterization D f := by simpa [IsGeodesicParameterization, f, hi] using hg
  have dist s : D (f s) B = L s := by simp [f, B, hi, hl]
  let F := 𝓝[>] (0 : ℝ)
  have small : Tendsto (fun e ↦ e) F (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ e in F, 0 < e := self_mem_nhdsWithin
  have near s := (small.mul_const s).eventually $
    Icc_mem_nhds (by simp : -1 < 0 * s) (by simp : 0 * s < 2)
  have unit {t} (ht : 0 ≤ t) : ∀ᶠ e in F, e * t ∈ Icc 0 1 := by
    filter_upwards [pos, (small.mul_const t).eventually (ge_mem_nhds (by simp : 0 * t < 1))]
      with e he h using ⟨by positivity, h⟩
  have lc {s} (hs : 0 ≤ s) : Tendsto (fun e ↦ L (e * s)) F (𝓝 (L 0)) := by
    have h := ((db s hs).mul small).add_const (L 0)
    simp at h
    exact h.congr' $ pos.mono fun e he ↦ by simp [he.ne']
  let C := {z // EncodedInteraction D (f 0) z}
  let base s : C := ⟨fun e ↦ f (e * s), |s|, by
    filter_upwards [near s, pos] with e h he
    simp [line 0 (by norm_num) _ h, abs_mul, abs_of_pos he]⟩
  rcases I.specialFiberDigitFiltration hD (f 0) with ⟨w, hw, up, lo, mono⟩
  have : Nonempty C := ⟨base 0⟩
  have make s t (hs : 0 ≤ s) (ht : 0 ≤ t) : ∃ z : C,
      (t = 0 → z = base s) ∧ w (base s) z = t * L 0 ∧
      ∀ᶠ e in F, P 1 (z.1 e) ∧ IsProportionalSegmentPoint D (f (e * s)) B (e * t) (z.1 e) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨base s, by simp [base, f, IsProportionalSegmentPoint, init, I.self hw, I.self hD]⟩
    have H := (unit ht.le).mono fun e he ↦ hm 0 (by decide) (f (e * s)) B _ (init ..) (init ..) he
    have l := (lc hs).const_mul t
    have p := H.mono fun e h ↦ h.2.1.trans $ by rw [dist, mul_assoc]
    exact ⟨⟨_, (base s).2.ofSubspaceFamily I hD l $ le p⟩, by simp [ht.ne'],
      le_antisymm (up _ _ _ _ l $ le p) (lo _ _ _ _ l $ ge p), H⟩
  choose! G G0 rad H using make
  have zero {s} (hs : 0 ≤ s) := G0 s 0 hs le_rfl rfl
  have seg {a c p q r} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hr : r ∈ Icc 0 1) : IsProportionalSegmentPoint w (G a c) (G p q) r (G ((1 - r) * a + r * p) ((1 - r) * c + r * q)) := by
    let s := (1 - r) * a + r * p
    let t := (1 - r) * c + r * q
    have ⟨h0, h1⟩ := hr
    have hs : 0 ≤ s := by positivity
    have ht : 0 ≤ t := by positivity
    let X := G a c
    let Y := G p q
    have l := (((lc ha).const_mul c).const_mul (1 - r)).add $ ((lc hp).const_mul q).const_mul r
    rw [← mul_assoc, ← mul_assoc r, ← add_mul] at l
    let O := base s
    let M := t * L 0
    -- Extend toward B so that z is a midpoint in the limit.
    have extend z {k} (h : w O z ≤ M) (l : Tendsto k F (𝓝 M))
        (hz : ∀ᶠ e in F, P 2 (z.1 e) ∧ D (z.1 e) B ≤ L (e * s) - e * k e) :
        ∃ y : C, (∀ᶠ e in F, IsProportionalSegmentPoint D (z.1 e) B (e * t) (y.1 e)) ∧ IsProportionalSegmentPoint w O y (1/2) z := by
      have T := ((lc hs).sub (small.mul l)).const_mul t
      simp at T
      have A := hz.and $ unit ht
      have E := A.mono fun e p ↦ (hm 2 (by decide) _ B _ p.1.1 (init ..) p.2).2
      have a := (A.and E).mono fun e ⟨⟨a, r⟩, d⟩ ↦
        d.1.trans_le $ (mul_le_mul_of_nonneg_left a.2 r.1).trans_eq $ mul_assoc ..
      let Y : C := ⟨_, z.2.ofSubspaceFamily I hD T a⟩
      refine ⟨Y, E, ?_⟩
      have u := up z Y _ _ T a
      have v := lo O Y _ _ (l.add T) $ by
        filter_upwards [hz, unit ht, E] with e a r d
        have c := I.upperTriangularBound hD (f (e * s)) (Y.1 e) B
        erw [dist, d.2] at c
        nlinarith only [a.2, r.2, c]
      constructor <;> linarith [I.upperTriangularBound hw O z Y]
    have J := (H a c ha hc).and $ H p q hp hq
    have E := J.mono fun e h ↦ hm 1 (by decide) _ _ r h.1.1 h.2.1 hr
    have A := ((J.and E).and $ (near a).and $ near p).mono fun e ⟨⟨z, d⟩, ea, ep⟩ ↦
      (I.conv hD hr (line.div_reindex_of_pos ea ep hr (u := e * s) $ by ring) d.2).trans_eq $ by
        rw [z.1.2.1, z.2.2.1, dist, dist, mul_assoc e, mul_assoc e, mul_left_comm _ e, mul_left_comm r e, ← mul_add]
    let U : C := ⟨_, O.2.ofSubspaceFamily I hD l A⟩
    rcases extend U (up O U _ _ l A) (by
      convert (((db s hs).sub ((db a ha).const_mul (1 - r))).sub ((db p hp).const_mul r)).add l using 2
      ring) (by
      filter_upwards [J, E, pos] with e z h he
      have v := I.conv hD hr h.2 $ I.self_proportional_segment_point hD B r
      simp [z.1.2.2, z.2.2.2, dist] at v
      refine ⟨h.1, v.trans_eq ?_⟩
      field_simp
      ring) with ⟨V, ev, dv⟩
    let Z := G s t
    rcases extend Z (rad s t hs ht).le ((lc hs).const_mul t) $
      (H s t hs ht).mono fun e h ↦ ⟨inc 1 _ h.1, h.2.2.trans_le $ by rw [dist]; linarith⟩
      with ⟨W, ew, dw⟩
    have m1 := (mono V W U Z (by
      filter_upwards [ev, ew, unit ht] with e v w' h
      have d := I.conv hD h v w'
      simp [I.self hD] at d
      exact d.trans (mul_le_of_le_one_left (I.nonneg hD ..) $ sub_le_self _ h.1))).1
    have m2 := I.conv hw (by norm_num) dv dw
    simp [IsProportionalSegmentPoint, eventually_and] at E
    rcases E with ⟨_, d, f⟩
    have e1 := (mono X U X Y (d.mono fun e h ↦
      h.trans_le $ mul_le_of_le_one_left (I.nonneg hD ..) h1)).2 _ d
    have e2 := (mono U Y X Y (f.mono fun e h ↦
      h.trans_le $ mul_le_of_le_one_left (I.nonneg hD ..) $ sub_le_self _ h0)).2 _ f
    have tri := I.upperTriangularBound hw
    constructor <;> linarith [I.self hw O, tri X U Z, tri Z U Y, tri X Z Y, I.comm hw U Z]
  refine ⟨_, I.pull hw (Function.uncurry G),
    fun x y hx hy r hr ↦ seg hx.1 hx.2 hy.1 hy.2 hr,
    fun s t u hs ht h ↦ ?_, fun s a t hs ha ht ↦ ?_, fun s t hs ht ↦ ?_, fun a ha ↦ ?_⟩ <;> dsimp
  · rcases h.eq_or_lt with rfl | h'
    · simp [I.self hw]
    have hu := ht.trans_lt h'
    have d := (seg hs (le_refl 0) hs hu.le (r := t/u) ⟨by positivity, (div_le_one hu).2 h⟩).2
    simp [one_sub_mul, div_mul_cancel₀ _ hu.ne',
      zero hs, rad s u hs hu.le] at d
    rw [d]
    field_simp
  · apply up _ _ _ _ tendsto_const_nhds
    filter_upwards [H s t hs ht, H a t ha ht, pos, near s, near a, unit ht] with e h k he es ea r
    have c := I.conv hD r h.2 k.2
    simp [I.self hD, line _ es _ ea, ← mul_sub, abs_mul, abs_of_pos he] at c
    exact c.trans $ mul_le_of_le_one_left (by positivity) $ sub_le_self _ r.1
  · rw [zero hs, zero ht]
    apply lo _ _ _ _ tendsto_const_nhds
    filter_upwards [pos, near s, near t] with e he es et
    simp [base, line _ es _ et, ← mul_sub, abs_mul, abs_of_pos he]
  · rcases ha with ⟨h, k⟩
    rw [zero (neg_le_iff_add_nonneg'.mp h)]
    have l := small.const_add (L a)
    simp at l
    apply up _ _ _ _ l
    filter_upwards [H 1 1 zero_le_one zero_le_one, near 1, pos, unit zero_le_one,
      small.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 2 - a))] with e z e1 he r h'
    have ea : e + a ∈ Icc (-1) 2 := ⟨by linarith, by linarith⟩
    have c := I.conv hD r (line.div_reindex_of_pos e1 ea r (u := e * (1 + a)) $ by ring) z.2
    have u := lip ea ⟨h, k.le⟩
    simp [abs_of_pos he] at u
    simp [I.self hD, dist] at c
    exact c.trans $ mul_le_mul_of_nonneg_left u he.le

lemma IsGeodesicDistanceProfile.flat {L} (hL : IsGeodesicDistanceProfile S L) : ∃ N, IsNormalizedCoordinateModel S N ∧ N (0, -1) = L 0 ∧
    ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  rcases hL.cat0_four_point_bound I with ⟨w, hw, mid, vert, upper, lower, last⟩
  have small : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- Contract both segments toward a common point to compare their lengths.
  have cmp {p x y : ℝ × ℝ} (h : 0 < x.1) (k : 0 < x.2) (hp : 0 ≤ p + x)
      (hy : 0 ≤ y) (hq : 0 ≤ p + y) : w x (p + x) ≤ w y (p + y) := by
    rcases (Eventually.and (Ioo_mem_nhdsGT one_pos) $
      ((small.mul_const y.1).eventually $ ge_mem_nhds $ by simpa using h).and $
        (small.mul_const y.2).eventually $ ge_mem_nhds $ by simpa using k).exists with ⟨r, hr, f, g⟩
    have hv := Ioo_subset_Icc_self hr
    have hs := sub_pos.mpr hr.2
    have hz : 0 ≤ (1 - r)⁻¹ • (x - r • y) := smul_nonneg (by positivity) $ sub_nonneg.mpr ⟨f, g⟩
    have c := I.conv hw hv (mid _ _ hz hy _ hv) $ mid _ _ hz hq _ hv
    have e := (mid x _ ⟨h.le, k.le⟩ hp _ hv).1
    simp [sub_smul, smul_add, sub_add_add_cancel] at e
    simp [smul_inv_smul₀ hs.ne', smul_add, sub_add_add_cancel, e, I.self hw] at c
    exact le_of_mul_le_mul_left c hr.1
  have gt (a : ℝ) := (eventually_gt_atTop (-a)).mono fun _ ↦ neg_lt_iff_pos_add'.mp
  have large (p : ℝ × ℝ) := (gt p.1).and $ gt p.2
  choose t ht hp using fun p ↦ ((eventually_gt_atTop 0).and $ large p).exists
  let o p := (t p, t p)
  have ho p : 0 ≤ o p := ⟨(ht p).le, (ht p).le⟩
  have pos p : 0 ≤ p + o p := ⟨(hp p).1.le, (hp p).2.le⟩
  let N p := w (o p) (p + o p)
  have rep {p} (x : ℝ × ℝ) (h : 0 < x.1) (k : 0 < x.2) (hx : 0 ≤ p + x) :
      N p = w x (p + x) :=
    le_antisymm (cmp (ht p) (ht p) (pos p) ⟨h.le, k.le⟩ hx) $ cmp h k hx (ho p) $ pos p
  have scale {r} (hr : r ∈ Icc (0 : ℝ) 1) p : N (r • p) = r * N p := by
    have h := (mid _ _ (ho p) (pos p) r hr).1
    have g := convex_Ici (0 : ℝ × ℝ) (ho p) (pos p) (sub_nonneg.mpr hr.2) hr.1 $ sub_add_cancel ..
    simp [sub_smul, smul_add, sub_add_add_cancel, add_comm (o p)] at h g
    rw [rep (o p) (ht p) (ht p) g, h]
  have axis a (ha : -1 ≤ a) : N (a, -1) = w (1 + a, 0) (1, 1) := by
    rw [rep (1, 1) one_pos one_pos (by constructor <;> simp; linarith), I.comm hw]
    simp [Prod.mk_add_mk, add_comm]
  refine ⟨N, ⟨?_, fun r hr p ↦ ?_, ?_⟩, ?_, fun a ha ↦ (axis a ha.1).trans_le $ last a ha⟩
  · refine I.lim atTop _ (fun t : ℝ ↦ I.pull hw fun u ↦ u + (t, t)) fun u v ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [large u, large v] with t hu hv
    rw [rep (v + (t, t)) hv.1 hv.2 (by rw [← add_assoc, sub_add_cancel]; exact ⟨hu.1.le, hu.2.le⟩),
      ← add_assoc, sub_add_cancel, I.comm hw]
  · rcases le_total r 1 with h | h
    · exact scale ⟨hr, h⟩ p
    have h' := zero_lt_one.trans_le h
    have e := scale ⟨inv_nonneg.2 hr, inv_le_one_of_one_le₀ h⟩ $ r • p
    rw [inv_smul_smul₀ h'.ne'] at e
    rw [e, mul_inv_cancel_left₀ h'.ne']
  · have a {s} (hs : 0 < s) : N (1, 0) = w (1, s) (2, s) := by
      rw [rep (1, s) one_pos hs (by constructor <;> simp; linarith)]
      norm_num [Prod.mk_add_mk]
    have h := lower 1 2 zero_le_one zero_le_two
    have u := upper 1 2 1 zero_le_one zero_le_two zero_le_one
    norm_num at h u
    refine le_antisymm ((a one_pos).trans_le u) ?_
    have lt := ((small.const_mul 2).mul_const (L 0)).const_sub 1
    simp at lt
    apply le_of_tendsto lt
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [a hs]
    linarith [I.upperTriangularBound hw (1, 0) (1, s) (2, 0), I.upperTriangularBound hw (1, s) (2, s) (2, 0),
      vert 1 0 s zero_le_one le_rfl $ le_of_lt hs, vert 2 0 s zero_le_two le_rfl $ le_of_lt hs, I.comm hw (2, s) (2, 0)]
  · simp [axis 0 (by norm_num), vert 1 0 1 zero_le_one le_rfl zero_le_one]
end LiftedFiltration.M
namespace LiftedFiltration.M
open Filter Topology Set
variable {S} (I : GeodesicDistanceAxioms S) {Y : Type} {d : Y → Y → ℝ}
  {N : ℝ × ℝ → ℝ}

include I
lemma IsNormalizedCoordinateModel.add (h : IsNormalizedCoordinateModel S N) (u v) : N (u + v) ≤ N u + N v := by
  simpa using I.upperTriangularBound h.1 u 0 (-v)
lemma IsNormalizedCoordinateModel.negateInput (h : IsNormalizedCoordinateModel S N) (v) : N (-v) = N v := by
  simpa using I.comm h.1 0 v

end LiftedFiltration.M

namespace LiftedFiltration
open TensorRestrictionTheory Filter Topology
variable (K : Type) [Field K]
def Spec Y D := D ∈ closure (Base K Y)

private lemma base_distance_closure_comm {Y D} (h : D ∈ closure (Base K Y)) (x y) : D x y = D y x :=
  closure_minimal (t := {D : Y → Y → ℝ | D x y = D y x})
    (by rintro _ ⟨V, _, _, _, φ, s, f, -, -, rfl⟩; exact congrArg (s * ·) (tensor_distance_comm ..))
    (isClosed_eq (by fun_prop) (by fun_prop)) h

open Set in
/-- The pointwise closure of scaled tensor valuation distances satisfies the geodesic distance axioms. -/
theorem spec_has_geodesic_distance_xs : M.GeodesicDistanceAxioms (Spec K) where
  self h x := closure_minimal (t := {D : _ → _ → ℝ | D x x = 0})
    (by rintro _ ⟨V, _, _, _, φ, s, f, hφ, -, rfl⟩; simp [hφ.tensor_distance_self])
    (isClosed_eq (by fun_prop) continuous_const) h
  comm h := base_distance_closure_comm K h
  upperTriangularBound h := triangle_of_base_distance_closure h
  pull h f := map_mem_closure (f := fun D : _ → _ → ℝ ↦ fun a b ↦ D (f a) (f b))
    (by fun_prop) h (by
      rintro _ ⟨V, _, _, _, φ, s, g, hφ, s0, rfl⟩
      exact ⟨V, ‹_›, ‹_›, ‹_›, φ, s, g ∘ f, hφ, s0, rfl⟩)
  scale h s s0 := map_mem_closure (f := fun D : _ → _ → ℝ ↦ fun a b ↦ s * D a b) (by fun_prop) h
    (by
      rintro _ ⟨V, _, _, _, φ, t, g, hφ, t0, rfl⟩
      exact ⟨V, ‹_›, ‹_›, ‹_›, φ, s * t, g, hφ, mul_pos s0 t0, by ext; ring⟩)
  lim F _ e he H := isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ H a b) (Eventually.of_forall he)
  rootDatumWeylElement := fun {Y D} h a c b b' e e' ↦ ⟨D a b + D a c + D a e + D a b' + D a e', fun m v statusFlagWeight ↦ by
    obtain ⟨l, hl⟩ := rootDatumWeylElement (K := K) m v statusFlagWeight
    refine ⟨l, le_of_continuous_bounds_on_closure (F := fun D ↦ l * D a c + m * D b e) (G := fun D ↦
      D a b + D a c + D a e + D a b' + D a e' + max (l * (D a b + D b b' + D b' c) + m * D b' e +
        (v + 1) * D b b') (l * (D a e + D e e' + D e' c) + m * D b e' - v * D e e'))
      h (by fun_prop) (by fun_prop) ?_⟩
    rintro _ ⟨V, _, _, _, φ, s, g, hφ, s0, rfl⟩
    have := mul_le_mul_of_nonneg_left (hl V φ hφ (g a) (g b) (g c) (g e) (g b') (g e')) s0.le
    simp only [mul_add, mul_max_of_nonneg _ _ s0.le] at this ⊢
    ring_nf at this ⊢
    exact this⟩
  sat := fun {Y D} h ↦ by
    let π : Y ⊕ Y × Y × ℝ → Y := Sum.elim id (·.1)
    let ρ : Y ⊕ Y × Y × ℝ → Y := Sum.elim id (·.2.1)
    obtain ⟨b, hb, h1, h3⟩ := exists_closed_fiber_of_dominated_lifts (s := Base K Y ×ˢ Ioi (0:ℝ)) (a := (D, 0))
      (t := {p : ((Y → Y → ℝ) × ℝ) × (Y ⊕ Y × Y × ℝ → Y ⊕ Y × Y × ℝ → ℝ) |
        p.2 ∈ closure (Base K _) ∧ (∀ u v, p.2 (.inl u) (.inl v) = p.1.1 u v) ∧
        ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, p.2 (.inl x) (.inr (x, y, r)) ≤ r * p.1.1 x y ∧
          p.2 (.inr (x, y, r)) (.inl y) ≤ (1 - r) * p.1.1 x y + p.1.2 ∧
          (∀ r', r ≤ r' → r' ≤ 1 →
            p.2 (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * p.1.1 x y + p.1.2) ∧
          ∀ x' y', p.2 (.inr (x, y, r)) (.inr (x', y', r)) ≤
            (1 - r) * p.1.1 x x' + r * p.1.1 y y' + p.1.2})
      (by
        simp only [ofPred_and, ofPred_forall]
        repeat' first
          | exact isClosed_closure.preimage continuous_snd
          | exact isClosed_le (by fun_prop) (by fun_prop)
          | exact isClosed_eq (by fun_prop) (by fun_prop)
          | apply IsClosed.inter
          | refine isClosed_iInter fun _ ↦ ?_)
      (fun z w a ↦ a.1 (π z) (ρ z) + a.1 (π z) (π w) + a.1 (π w) (ρ w))
      (fun z w ↦ by fun_prop) (by
        rintro ⟨D, ε⟩ ⟨hD, ε0 : 0 < ε⟩
        obtain ⟨d', hd', e1, e2, hFirstDerivedBound⟩ := Base.saturateSubspace hD ε0
        have k : ∀ z, d' (.inl (π z)) z ≤ D (π z) (ρ z) := by
          rintro (u | ⟨x, y, r⟩)
          exacts [(e1 u u).le, e2 x y r]
        refine ⟨d', ⟨subset_closure hd', e1, hFirstDerivedBound⟩, fun z w ↦ ?_⟩
        obtain ⟨boundWitness, val_table_size_le_pow⟩ := Base.pointwise_bound hd' (fun z ↦ .inl (π z)) z w
        refine ⟨boundWitness, val_table_size_le_pow.trans ?_⟩
        dsimp only
        rw [e1]
        linarith [k z, k w])
      (by rw [closure_prod_eq, closure_Ioi]; exact mk_mem_prod h le_rfl)
    simp only [add_zero] at hb h1 h3
    refine ⟨_, b, .inl, fun x y r ↦ .inr (x, y, r), hb, h1, fun x y r hr ↦ ?_,
      fun x y r hr r' hr' ↦ ?_, fun x y x' y' r hr ↦ (h3 r hr.1 hr.2 x y).2.2.2 x' y'⟩
    · obtain ⟨a1, a2, -⟩ := h3 r hr.1 hr.2 x y
      have := triangle_of_base_distance_closure hb (.inl x) (.inr (x, y, r)) (.inl y)
      simp only [M.IsProportionalSegmentPoint, h1] at this ⊢
      constructor <;> linarith
    · rcases le_total r r' with hOrderOrSquareRelation | hOrderOrSquareRelation
      · rw [abs_of_nonpos (sub_nonpos.2 hOrderOrSquareRelation), neg_sub]
        exact (h3 r hr.1 hr.2 x y).2.2.1 r' hOrderOrSquareRelation hr'.2
      · rw [abs_of_nonneg (sub_nonneg.2 hOrderOrSquareRelation), base_distance_closure_comm K hb]
        exact (h3 r' hr'.1 hr'.2 x y).2.2.1 r hOrderOrSquareRelation hr.2

end LiftedFiltration
namespace LiftedFiltration
open Finset TensorRestrictionTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
open Real in
lemma card_weighted_profiles_le_exp n m l k (hZeroIndexInstance : 0 < k) (hk : m ≤ k * k) : (#(inducedValuation n m l) : ℝ) ≤ 2 ^ (6 * k) := by
  have hSplitAlongFiltration : (0:ℝ) < k := by exact_mod_cast hZeroIndexInstance
  set P : ℕ → ℝ := fun r ↦ (r + 1 + k : ℝ) ^ 2 / ((r + 1) * (r + 1 + 2 * k)) with hP
  have hTelescopingSum : ∀ N : ℕ, (∏ r ∈ range N, P r) * (N + 2 * k).choose k =
      ((N + k).choose k * (2 * k).choose k : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have c1 := Nat.choose_mul_succ_eq (N + k) k; have c2 := Nat.choose_mul_succ_eq (N + 2 * k) k
      rw [show N + k + 1 - k = N + 1 by omega, Nat.add_right_comm] at c1
      rw [show N + 2 * k + 1 - k = N + 1 + k by omega, Nat.add_right_comm] at c2
      rify at c1 c2
      rw [prod_range_succ, hP]
      generalize Finset.prod (M := ℝ) (range N) _ = Q at *
      field_simp
      linear_combination (N + 1 + k) * (N + 1 + 2 * k) * ih - Q * (N + 1 + k) * c2 +
        ((2 * k).choose k) * (N + 1 + 2 * k) * c1
  have hGeneratingProductBound : (∏ r ∈ range n, P r) ≤ 2 ^ (2 * k) := le_of_mul_le_mul_right ((hTelescopingSum n).trans_le (by
      rw [mul_comm]
      exact_mod_cast Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_choose k (by omega))))
    (by exact_mod_cast Nat.choose_pos (by omega))
  obtain ⟨x, hx⟩ : ∃ x, x = exp (1 / k) := ⟨_, rfl⟩
  have x1 := hx ▸ one_lt_exp_iff.2 (by positivity)
  have gen : #(inducedValuation n m l) • x⁻¹ ^ m ≤
      ∏ r : Fin n, ∑ i ∈ range (m + 1), (x⁻¹ ^ (2 * r.1 + 1)) ^ i := by
    rw [prod_univ_sum]
    refine (card_nsmul_le_sum _ _ _ fun S hS ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ ↦ by positivity)
    simp only [← pow_mul, prod_pow_eq_pow_sum, ← (mem_filter.1 hS).2.1, wt, mul_comm, le_refl]
  have fac := gen.trans (prod_le_prod₀ (fun _ _ ↦ by positivity) (g := fun r : Fin n ↦ P r ^ 2)
      fun r _ ↦ by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u * k = r + 1 := ⟨_, div_mul_cancel₀ _ hSplitAlongFiltration.ne'⟩
    have u0 : 0 < u := by by_contra q; nlinarith [r.1.cast_nonneg (α := ℝ)]
    have ex : 1 + u + u ^ 2 / 2 ≤ x ^ (2 * r.1 + 1) :=
      (quadratic_le_exp_of_nonneg u0.le).trans (by
      rw [hx, ← exp_nat_mul]; gcongr; rw [mul_one_div, le_div_iff₀ hSplitAlongFiltration]; push_cast
      linarith [r.1.cast_nonneg (α := ℝ)])
    simp only [hP]
    rw [inv_pow, ← hu, show (u * k + k) ^ 2 / (u * k * (u * k + 2 * k)) = (u + 1) ^ 2 / (u *
        (u + 2))
      by field_simp, div_pow, le_div_iff₀ (by positivity)]
    generalize x ^ _ = y at *
    have hSecondParameterCondition : 0 < y := by nlinarith
    have geodesicInterpolate := congrArg (y * ·) (mul_neg_geom_sum y⁻¹ (m + 1))
    simp only [← mul_assoc, mul_sub, mul_inv_cancel₀ hSecondParameterCondition.ne'] at geodesicInterpolate
    have s1 : 1 ≤ ∑ i ∈ range (m + 1), y⁻¹ ^ i := by rw [sum_range_succ']; simp; positivity
    generalize ∑ i ∈ range (m + 1), y⁻¹ ^ i = σ at *
    have : (σ - 1) * (u * (u + 2)) ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ex (sub_nonneg.2 s1),
        (by positivity : 0 < y * y⁻¹ ^ (m + 1))]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ u * (u + 2))])
  rw [prod_pow, ← prod_range P, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at fac
  refine fac.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hGeneratingProductBound 2) (?_ : _ ≤ (2 ^ 2 : ℝ) ^ k)
    (by positivity) (by positivity)).trans_eq (by rw [← pow_mul 2 2 k]; ring))
  refine (pow_le_pow_right₀ x1.le hk).trans ?_
  rw [pow_mul, hx, ← exp_nat_mul, mul_one_div_cancel hSplitAlongFiltration.ne']; gcongr
  have h1 := add_one_le_exp (-(1/2)); have h2 := exp_pos (1/2)
  rw [exp_neg, le_inv_comm₀ (by norm_num) h2] at h1
  rw [← add_halves 1, exp_add]; nlinarith
lemma ultraproduct_class_pow (n m l k : ℕ) : #(inducedValuation n m l) ^ k ≤ #(inducedValuation (n * k) (k * k * m) (k * l)) := by
  have odd : ∀ k : ℕ, ∑ i : Fin k, (2 * (i : ℕ) + 1) = k * k := fun k ↦ by
    induction k <;> simp [Fin.sum_univ_castSucc, *] <;> ring
  calc #(inducedValuation n m l) ^ k = #(Fintype.piFinset fun _ : Fin k ↦ inducedValuation n m l) := by simp
    _ ≤ _ := card_le_card_of_injOn
        (fun f r ↦ f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) ?_
        fun f _ g _ h ↦ funext fun i ↦ funext fun r ↦ by
          simpa using congr_fun h (finProdFinEquiv (r, i))
  intro f hf
  simp only [mem_coe, Fintype.mem_piFinset, inducedValuation, mem_filter] at hf
  have e : ∀ i, ∑ r, f i r * (2 * (i + k * r : ℕ) + 1) + k * l = (2 * i + 1) * l + k * m :=
      fun i ↦ by
    rw [← (hf i).2.1, ← (hf i).2.2, wt]; simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by ring
  have := Fintype.sum_congr _ _ e
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, odd] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  have hPreimageEq : wt (fun r ↦ f (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1) = k * k * m := by
    rw [wt, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    linarith
  exact mem_filter.2 ⟨mem_bounded_profiles_of_weight_le hPreimageEq.le, hPreimageEq, by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]; simp [fun i ↦ (hf i).2.2]⟩

lemma polynomial_growth_bound : ∃ c : ℝ, 0 < c ∧ (∀ n m l, (#(inducedValuation n m l) : ℝ) ≤ 2 ^ (c * √m)) ∧
    (∀ n j, (#(weightedExponentPairs n j) : ℝ) ≤ (j + 1) ^ 4 * 2 ^ (c * √(2 * j))) ∧
    ∀ c' < c, 0 < c' → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∃ n l, 2 ^ (c' * √m * k) ≤ (#(inducedValuation n
        (k * k * m) l) : ℝ) := by
  let F : ℕ × ℕ × ℕ → ℝ := fun p ↦ Real.logb 2 #(inducedValuation p.1 p.2.1 p.2.2) / √p.2.1
  have subspaceRank : ∀ (N : ℕ) (r : ℝ), 0 ≤ r → (Real.logb 2 N ≤ r ↔ (N:ℝ) ≤ 2 ^ r) := fun N r hBoundaryCase ↦ by
    rcases N with _ | N
    · simp [hBoundaryCase]; positivity
    · exact Real.logb_le_iff_le_rpow one_lt_two (by positivity)
  have pointwise_bound : BddAbove (Set.range F) := ⟨12, by
    rintro _ ⟨⟨n, m, l⟩, rfl⟩
    rcases m.eq_zero_or_pos with rfl | m0
    · simp [F]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ((subspaceRank _ _ (by positivity)).2
      ((card_weighted_profiles_le_exp n m l _ m.sqrt.succ_pos m.lt_succ_sqrt.le).trans ?_))
    rw [← Real.rpow_natCast]; gcongr; · norm_num
    have := Real.nat_sqrt_le_real_sqrt (a := m)
    have := Real.one_le_sqrt.2 (show (1:ℝ) ≤ m by exact_mod_cast m0)
    push_cast; linarith⟩
  have c0 := lt_of_lt_of_le (div_pos (Real.logb_pos one_lt_two (by
    exact_mod_cast one_lt_card.2 ⟨![1, 0, 1], by simp [inducedValuation, boundedExponentProfiles, wt, Fin.sum_univ_succ,
        Fin.forall_fin_succ],
      ![0, 2, 0], by simp [inducedValuation, boundedExponentProfiles, wt, Fin.sum_univ_succ,
          Fin.forall_fin_succ], by simp⟩)) (by simp))
    (le_ciSup pointwise_bound (3, 6, 2))
  have up : ∀ n m l, (#(inducedValuation n m l) : ℝ) ≤ 2 ^ (iSup F * √m) := fun n m l ↦ by
    rcases m.eq_zero_or_pos with rfl | m0
    · simpa using (show #(inducedValuation n 0 l) ≤ _ from card_filter_le ..).trans (by simp [boundedExponentProfiles] : #(boundedExponentProfiles
        (n := n) 0) ≤ 1)
    exact (subspaceRank _ _ (by positivity)).1 ((div_le_iff₀ (by positivity)).1 (le_ciSup pointwise_bound (n, m, l)))
  refine ⟨_, c0, up, fun n j ↦ ?_, fun c' hc c1 ↦ ?_⟩
  · have swapInteriorLabel : ∀ S : Fin n → ℕ, ∑ r, S r ≤ wt S := fun S ↦ sum_le_sum fun r _ ↦ by nlinarith
    refine (Nat.cast_le.2 ((card_le_card (t := ({p ∈ (range (j + 1) ×ˢ range (j + 1))     ×ˢ range
        (j + 1) ×ˢ
      range (j + 1) | p.1.1 + p.2.1 ≤ j}).biUnion fun p ↦ inducedValuation n p.1.1 p.1.2 ×ˢ inducedValuation n p.2.1 p.2.2)
      fun p hp ↦ ?_).trans card_biUnion_le)).trans ?_
    · have := (mem_filter.1 hp).2; have := swapInteriorLabel p.1; have := swapInteriorLabel p.2
      exact mem_biUnion.2 ⟨((wt p.1, ∑ r, p.1 r), wt p.2, ∑ r, p.2 r), by simp; omega,
          by simp [inducedValuation, mem_bounded_profiles_of_weight_le]⟩
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (2 ^ (iSup F * √(2 * j))) fun p hp ↦ ?_).trans ?_
    · have : (p.1.1 + p.2.1 : ℝ) ≤ j := by exact_mod_cast (mem_filter.1 hp).2
      rw [card_product, Nat.cast_mul]
      refine (mul_le_mul (up ..) (up ..) (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add two_pos, ← mul_add]; gcongr; · norm_num
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sq_sqrt p.1.1.cast_nonneg, Real.sq_sqrt p.2.1.cast_nonneg,
          sq_nonneg (√p.1.1 - √p.2.1)]
    · rw [nsmul_eq_mul]; gcongr
      exact_mod_cast (card_filter_le ..).trans_eq (by simp; ring)
  obtain ⟨⟨n, m, l⟩, hm⟩ := exists_lt_of_lt_ciSup hc
  have m0 := m.eq_zero_or_pos.resolve_left (by rintro rfl; simp [F] at hm; linarith)
  refine ⟨m, m0, fun k ↦ ⟨_, _, le_trans ?_ (Nat.cast_le.2 (ultraproduct_class_pow n m l k))⟩⟩
  rw [Real.rpow_mul_natCast two_pos.le, Nat.cast_pow]; gcongr
  exact le_of_not_ge fun e ↦ hm.not_ge (div_le_of_le_mul₀ (by positivity) c1.le ((subspaceRank _ _
      (by positivity)).2 e))

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V]
  {φ : FiniteAlphabetTensor K V → ℝ} [Fintype X]
  [Fintype Y] [Fintype ι]
open Fintype in
lemma four_tensor_factor_valuation_le (h : CoordinateSubspace φ) {l m r} (hl : (card X : ℝ) ≤ 2 ^ l) (hm :
    (card Y : ℝ) ≤ 2 ^ m)
    (hr : (card ι : ℝ) ≤ 2 ^ r) a b c e p q (α β : X × Y → ι → K) :
    φ (ofFiniteTensor (fourVertexTensor a b c e fun x y z w ↦ ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a p + m * d φ b p + l * d φ c q + m * d φ e q + r * d φ p q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.four_tensor_move_first_bound hl a b c e p _).trans ?_; gcongr
  refine (h.four_tensor_move_first_bound hm _ _ _ _ p _).trans ?_; gcongr
  refine (h.four_tensor_move_first_bound hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.four_tensor_move_first_bound hm _ _ _ _ q _).trans ?_; gcongr
  exact h.extendedFilteredRank hr p q (fun s : X × Y × X × Y ↦ α (s.1, s.2.1)) fun s ↦ β s.2.2

/-- States the weighted four-cycle inequality comparing the two diagonal distances with side distances and quadratic errors. -/
def SatisfiesFourCycleMetricBound {Y : Type} (d : Y → Y → ℝ) (x y θ : ℝ) a b c e p p' q q' :=
  θ * (2 * (x * d a c + y * d e b)) ≤ θ * (x * (d a p + d c p' + d a q + d c q') + y *
      (d b p + d e p' + d e q + d b q'))
    + x ^ 2 + y ^ 2 + θ ^ 2 * (d p p' ^ 2 + d q q' ^ 2) / 2
open Real in
set_option maxHeartbeats 600000 in
/-- Tensor valuation distances satisfy the scaled four-cycle comparison for natural weights and positive scale. -/
lemma four_cycle_bound_of_tensor_valuation (h : CoordinateSubspace φ) (x y : ℕ) {θ : ℝ} (normOrScale : 0 < θ) (a b c e p p' q q') :
    SatisfiesFourCycleMetricBound (d φ) x y θ a b c e p p' q q' := by
  obtain ⟨κ, hGrowthConstantPositive, hUniformUpperBound, G2, hUniformConstructionBound⟩ := polynomial_growth_bound
  refine le_of_mul_le_mul_left (le_of_tendsto (x := 𝓝[<] κ)
      ((tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsLT hGrowthConstantPositive) fun κ' hκ ↦ ?_)) hGrowthConstantPositive
  obtain ⟨m, m0, hUniformConstructionBound⟩ := hUniformConstructionBound κ' hκ.2 hκ.1
  have s0 : 0 < √m := by positivity
  refine le_of_mul_le_mul_left (left_le_of_paired_comparison (le_of_pow_le_polynomial_mul_pow (C := (4 *
      ((x * x + y * y) * m) + 1) ^ 12) 24 (by positivity)
    fun t ↦ ?_)) (by positivity : 0 < 2 * √m / θ)
  obtain ⟨n, l, A1⟩ := hUniformConstructionBound (t * x); obtain ⟨n', l', A2⟩ := hUniformConstructionBound (t * y)
  obtain ⟨Ψ, H1, H2⟩ := endpointFactorization K n (t * x * (t * x) * m) l n' (t * y * (t * y) * m) l'
  have cd : ∀ {n l} {k : ℕ}, 2 ^ (κ' * √m * k) ≤ (#(inducedValuation n (k * k * m) l) : ℝ) →
      2 ^ (κ' * √m * k * 2) ≤ (Fintype.card (inducedValuation n (k * k * m) l × inducedValuation n (k * k * m) l) : ℝ) ∧
      (Fintype.card (inducedValuation n (k * k * m) l × inducedValuation n (k * k * m) l) : ℝ) ≤ 2 ^ (κ *
          (k * √m) * 2) := fun {n l k} hb ↦ by
    have := hUniformUpperBound n (k * k * m) l
    rw [Nat.cast_mul, sqrt_mul (by positivity), Nat.cast_mul,
        sqrt_mul_self k.cast_nonneg] at this
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, mul_two, rpow_add two_pos]
    constructor <;> gcongr
  have hD : ((4 * (t * x * (t * x) * m + t * y *
      (t * y) * m) : ℕ) : ℝ) = 4 * ((x * x + y * y) * m) * t ^ 2 := by
    push_cast; ring
  generalize 4 * (_ + _) = D at *
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (D + 1 : ℝ) = 2 ^ L := ⟨_,
      (rpow_logb two_pos (by norm_num) (by positivity)).symm⟩
  have hExponentNonneg : 0 ≤ L := left_le_of_paired_comparison (by rw [← hL]; simp)
  have cr : ∀ n, ∀ j ≤ D, (Fintype.card (weightedExponentPairs n j × Fin (j + 1)) : ℝ) ≤ 2 ^ (L *
      (5:ℕ) + κ * √(2 * j)) :=
    fun n j hj ↦ by
      rw [rpow_add two_pos, rpow_mul_natCast two_pos.le, ← hL, Fintype.card_prod,
          Fintype.card_coe,
        Fintype.card_fin, pow_succ, mul_right_comm]
      push_cast; gcongr; refine (G2 n j).trans ?_; gcongr
  obtain ⟨j, hParallelToSecondPair⟩ := Finite.exists_max fun j : Fin (D + 1) ↦ φ (ofFiniteTensor (fourVertexTensor a e c b fun x y z w ↦ Ψ j
      (x, y) (z, w)))
  have lo := mul_le_mul (h.pow_le_triple_indicator_of_le_card (cd A1).1 a c c) (h.pow_le_triple_indicator_of_le_card
      (cd A2).1 e b b) (by positivity) (h.entropyProfile_nonneg _)
  rw [← h.mul', ← rpow_add two_pos] at lo
  have lo := lo.trans (le_trans (h.subtractProfiles (fun _ s ↦ (s.1, s.2, s.1, s.2)) fun z ↦ by
    simp [tensorProductLocalFactorization, localParameter, fourVertexTensor, unitStep, ← ite_and, and_comm]) (h.comparison_bound_of_compatibility (G := fourVertexTensor a e c b
    fun x y z w ↦ if (x, y) = (z, w) then 1 else 0) _ (fun z ↦ by simp only [fourVertexTensor, ← H1,
        sum_range]) hParallelToSecondPair))
  obtain ⟨⟨hIntersectionComparison, α, β, hIndexDecomposition⟩, hComplementaryIdentity, α', β', E2⟩ := H2 j j.is_le
  have hFirstTensorValuationBound := four_tensor_factor_valuation_le h (cd A1).2 (cd A2).2 (cr hIntersectionComparison j j.is_le) a e c b q q' α β
  have hSecondTensorValuationBound := le_trans (h.subtractProfiles (S := fourVertexTensor a e c b fun x y z w ↦ Ψ j (x, y) (z, w)) (fun _ s ↦ (s.1,
      s.2.2.2, s.2.2.1,
    s.2.1)) fun z ↦ by exact E2 (_, _) (_, _))
    (four_tensor_factor_valuation_le h (cd A1).2 (cd A2).2 (cr hComplementaryIdentity _ (D.sub_le j)) a b c e p p' α' β')
  simp only [← hIndexDecomposition] at hFirstTensorValuationBound
  rw [Fintype.card_fin, Nat.cast_succ, hL] at lo
  have hFirstTensorValuationBound := lo.trans (mul_le_mul_of_nonneg_left hFirstTensorValuationBound (by positivity))
  have hSecondTensorValuationBound := lo.trans (mul_le_mul_of_nonneg_left hSecondTensorValuationBound (by positivity))
  rw [← rpow_add two_pos] at hFirstTensorValuationBound hSecondTensorValuationBound
  have U := add_le_add (left_le_of_paired_comparison hFirstTensorValuationBound) (left_le_of_paired_comparison hSecondTensorValuationBound)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (?_ : (2:ℝ) ^ (L * (12:ℕ)) ≤ _) (by positivity))
  swap
  · rw [rpow_mul_natCast two_pos.le, ← hL, hD, pow_mul _ 2 12, ← mul_pow]; gcongr
    nlinarith [(by positivity : (0:ℝ) ≤ (x * x + y * y) * m * (2 * t + 1)), t.cast_nonneg (α := ℝ)]
  rw [← rpow_mul_natCast two_pos.le, ← rpow_mul_natCast two_pos.le,
      ← rpow_add two_pos]
  gcongr; · norm_num
  rcases t.eq_zero_or_pos with rfl | t0
  · simpa
  have R := add_le_add (sq_sqrt (by positivity : (0:ℝ) ≤ 2 * j)).le
    (sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (D - j : ℕ))).le
  rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' j.is_le, hD,
      ← mul_self_sqrt m.cast_nonneg] at R
  have hConstantInputLowerScaleLimit := mul_le_mul_of_nonneg_left (h.tensor_distance_le_one p p') hExponentNonneg
  have hCombinedLookupBound := mul_le_mul_of_nonneg_left (h.tensor_distance_le_one q q') hExponentNonneg
  change _ * d φ a c + _ * d φ e b + (_ * d φ a c + _ * d φ e b) ≤ _ at U
  generalize √(2 * j : ℝ) = r1, √(2 * (D - j : ℕ) : ℝ) = r2, √m = s at *
  have : r1 * d φ q q' + r2 * d φ p p' ≤ 2 * s / θ * t * (x ^ 2 + y ^ 2 + θ ^ 2 *
      (d φ p p' ^ 2 + d φ q q' ^ 2) / 2) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * s * t * θ)
    rw [← mul_assoc, show 4 * s * t * θ * (2 * s / θ * t) = 8 * s ^ 2 * t ^ 2 by field_simp; ring]
    linarith [sq_nonneg (r1 - 2 * s * t * θ * d φ q q'), sq_nonneg (r2 - 2 * s * t * θ * d φ p p')]
  have := mul_le_mul_of_nonneg_left this hGrowthConstantPositive.le
  have E : ∀ u v, 2 * s / θ * (u * (θ * v)) = 2 * s * u * v := fun u v ↦ by field_simp
  simp only [id, mul_add κ, mul_add (2 * s / θ), E]; push_cast at U ⊢
  linarith
/-- Every distance in the spectrum satisfies the four-cycle comparison for nonnegative weights. -/
theorem four_cycle_bound_of_distance_spectrum {Y D} (h : Spec K Y D) {x y} (x0 : 0 ≤ x) (hSecondParameterCondition : 0 ≤ y) (a b c e p p' q q') :
    SatisfiesFourCycleMetricBound D x y 1 a b c e p p' q q' := by
  have key : ∀ t : ℝ, 0 < t →
      SatisfiesFourCycleMetricBound D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q' := fun t t0 ↦ by
    refine closure_minimal (t := {D | SatisfiesFourCycleMetricBound D (⌊x * t⌋₊ / t) (⌊y * t⌋₊ / t) 1 a b c e p p' q q'})
      (fun D hD ↦ ?_) (by unfold SatisfiesFourCycleMetricBound; exact isClosed_le (by fun_prop) (by fun_prop)) h
    obtain ⟨V, _, _, _, φ, s, f, hφ, s0, rfl⟩ := hD
    have := four_cycle_bound_of_tensor_valuation hφ ⌊x * t⌋₊ ⌊y * t⌋₊ (mul_pos t0 s0) (f a) (f b) (f c) (f e)
      (f p) (f p') (f q) (f q')
    unfold SatisfiesFourCycleMetricBound at this ⊢
    refine le_of_mul_le_mul_right ?_ (pow_pos t0 2)
    convert this using 1 <;> field_simp <;> ring
  have hc : IsClosed {z : ℝ × ℝ | SatisfiesFourCycleMetricBound D z.1 z.2 1 a b c e p p' q q'} := by
    unfold SatisfiesFourCycleMetricBound; exact isClosed_le (by fun_prop) (by fun_prop)
  exact hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop x0).prodMk_nhds
    (tendsto_nat_floor_mul_div_atTop hSecondParameterCondition)) ((eventually_gt_atTop 0).mono key)

variable {N} (n : M.IsNormalizedCoordinateModel (Spec K) N)
include n
/-- A normalized homogeneous plane model from the tensor distance spectrum satisfies the parallelogram identity. -/
theorem normalized_plane_parallelogram (u v) : N (u + v) ^ 2 + N (u - v) ^ 2 = 2 * N u ^ 2 + 2 * N v ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  have n0 := fun u ↦ by simpa using I.nonneg n.1 u 0
  have moveSpectralAxis : ∀ u, N (u + u) = 2 * N u := fun u ↦ by rw [← two_smul ℝ, n.2.1 _ two_pos.le]
  have hScaledPrimeConv : ∀ s δ (k : ℕ), 0 < k → ∃ z, k * (N (z + δ) + N (z - δ) + 2 * N s) ≤ k * (2 * N
      (z + s)) + 6 * N δ :=
    fun s δ k hZeroIndexInstance ↦ by
      let g : ℕ → ℝ × ℝ := fun j ↦ (k * k : ℝ) • s + (j:ℝ) • δ
      have g1 : ∀ j, g (j + 1) = g j + δ := fun j ↦ by simp only [g]; push_cast; module
      obtain ⟨j, hj, shift_scale_tendsto_atTop⟩ := exists_le_of_sum_le (s := range k) (g := fun _ ↦ 2 * N δ)
        (f := fun j ↦
        k * ((N (g (j + 1 + 1)) - N (g (j + 1))) - (N (g (j + 1)) - N
            (g j)))) (by simp [hZeroIndexInstance.ne']) (by
          rw [← mul_sum, sum_range_sub fun j ↦ N (g (j + 1)) - N (g j), sum_const, card_range,
              nsmul_eq_mul, g1, g1]
          have := n.add I (g 0 + δ) (-δ); rw [n.negateInput I, add_neg_cancel_right] at this
          gcongr; linarith [n.add I (g k) δ])
      refine ⟨g (j + 1), ?_⟩
      rw [← g1, sub_eq_of_eq_add (g1 j)]
      have h1 := n.add I ((k * k : ℝ) • (g (j + 1) + s)) ((j + 1 : ℝ) • δ)
      have h2 := n.add I (g (j + 1)) (-((j + 1 : ℝ) • δ))
      rw [show _ + _ = (k * k + 1 : ℝ) • g (j + 1) by simp only [g]; push_cast; module] at h1
      rw [n.negateInput I, show _ + _ = (k * k : ℝ) • s by simp only [g]; push_cast; module] at h2
      simp (disch := positivity) only [n.2.1] at h1 h2
      have h3 := mul_le_mul_of_nonneg_right (show
          (j + 1 : ℝ) ≤ k by exact_mod_cast mem_range.1 hj) (n0 δ)
      have : k * (N (g (j + 1)) + N s) ≤ k * N (g (j + 1) + s) + 2 * N δ :=
        le_of_mul_le_mul_left (by linarith) (by positivity : (0:ℝ) < k)
      linarith
  have key : ∀ s δ, 2 * N s ^ 2 + 2 * N δ ^ 2 ≤ N (s + δ) ^ 2 + N (s - δ) ^ 2 := fun s δ ↦ by
    by_contra hq
    have hq := sub_pos.2 (not_le.1 hq)
    obtain ⟨k, hk⟩ := exists_nat_gt (24 * N s * N δ / _)
    have hZeroIndexInstance : 0 < k := by exact_mod_cast (div_nonneg
        (by have := n0 s; have  := n0 δ; positivity) hq.le).trans_lt hk
    rw [div_lt_iff₀ hq] at hk
    obtain ⟨z, hz⟩ := hScaledPrimeConv s δ k hZeroIndexInstance; obtain ⟨w, hw⟩ := hScaledPrimeConv δ s k hZeroIndexInstance
    have := four_cycle_bound_of_distance_spectrum n.1 (n0 (s + s)) (n0
        (δ + δ)) (z + s) (w + δ) (-(z + s)) (-(w + δ)) (s + δ) (-(s + δ)) (s - δ)
      (-(s - δ))
    have e1 : ∀ a b, N (-a - b) = N (a + b) := fun a b ↦ by rw [← n.negateInput I]; congr 1; abel
    have e2 : ∀ a b, N (-a - -b) = N (a - b) := fun a b ↦ by rw [← n.negateInput I]; congr 1; abel
    simp only [SatisfiesFourCycleMetricBound, e2] at this
    simp only [e1, sub_neg_eq_add, moveSpectralAxis] at this
    rw [show z + s - (s + δ) = z - δ by abel, show z + s - (s - δ) = z + δ by abel,
      show w + δ - (s + δ) = w - s by abel, show w + δ + (s - δ) = w + s by abel] at this
    linarith [mul_le_mul_of_nonneg_left this k.cast_nonneg, mul_le_mul_of_nonneg_left hz (n0 s),
      mul_le_mul_of_nonneg_left hw (n0 δ)]
  have := key (u + v) (u - v)
  rw [show u + v + (u - v) = u + u by abel, show u + v - (u - v) = v + v by abel, moveSpectralAxis, moveSpectralAxis] at this
  linarith [key u v]
omit n
end
end LiftedFiltration
namespace LiftedFiltration
open Finset TensorRestrictionTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {K V J X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J] [Fintype X] [Fintype Y] {φ : FiniteAlphabetTensor K V → ℝ}
instance : Inhabited (V ⊕ J) := ⟨.inl default⟩
/-- Sums a tensor over the added vertices with a product of local weights. -/
def weightedVertexContraction (f : J → X → K) (T : (V ⊕ J → X) → K) x :=
  ∑ t : J → X, (∏ j, f j (t j)) * T (Sum.elim x t)
/-- Extends a tensor to a larger vertex set by ignoring the additional vertices. -/
def extendTensorByUnusedVertices (J : Type) (T : (V → X) → K) (z : V ⊕ J → X) := T fun v ↦ z (.inl v)
lemma weighted_contraction_preserves_restriction {S : (V ⊕ J → X) → K} {T : (V ⊕ J → Y) → K} (h : SpectralResolution S T) (f) :
    ∃ f', SpectralResolution (weightedVertexContraction f S) (weightedVertexContraction f' T) := by
  obtain ⟨A, hA⟩ := h
  have e (F : (V ⊕ J → Y) → K) : ∑ w, F w = ∑ y, ∑ s, F (Sum.elim y s) := by
    rw [← (Equiv.sumArrowEquivProdArrow V J Y).symm.sum_comp, Fintype.sum_prod_type]; rfl
  refine ⟨fun j b ↦ ∑ a, f j a * A (.inr j) a b, fun v ↦ A (.inl v), fun x ↦ ?_⟩
  simp only [weightedVertexContraction, hA, e, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum,
    prod_mul_distrib, mul_sum, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm.trans
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring))
open Equiv in
lemma weighted_contraction_tensor_prod_eq (f : J → X × Y → K) (S : (V ⊕ J → X) → K) (T : (V ⊕ J → Y) → K) (x) :
    weightedVertexContraction f (tensorProductLocalFactorization S T) x =
    ∑ s : J → X, ∑ t : J → Y, (∏ j, f j (s j, t j)) * (S (Sum.elim (fun v ↦ (x v).1) s) *
      T (Sum.elim (fun v ↦ (x v).2) t)) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (arrowProdEquivProdArrow J (fun _ ↦ X) (fun _ ↦ Y)) _ _
    fun t ↦ ?_
  simp only [tensorProductLocalFactorization, arrowProdEquivProdArrow, coe_fn_mk, Prod.mk.eta]
  congr 3 <;> ext (_ | _) <;> rfl
lemma weighted_contraction_of_extended_prod (f : J → X × Y → K) (S : (V → X) → K) (T : (V ⊕ J → Y) → K) :
    weightedVertexContraction f (tensorProductLocalFactorization (extendTensorByUnusedVertices J S) T) = tensorProductLocalFactorization S (weightedVertexContraction (fun j t ↦ ∑ s, f j (s, t)) T) := by
  funext x
  rw [weighted_contraction_tensor_prod_eq]
  simp only [tensorProductLocalFactorization, weightedVertexContraction, extendTensorByUnusedVertices, Sum.elim_inl, Fintype.prod_sum, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

variable {Z : Type} {D} (h : Spec K Z D)
include h
lemma geodesic_midpoint_sq_distance_le {γ : ℝ → Z} {l : ℝ} (hFirstCoordinateCase : 0 < l)
    (g : ∀ s ∈ Set.Icc (-1:ℝ) 2, ∀ t ∈ Set.Icc (-1:ℝ) 2, D (γ s) (γ t) = |s - t| * l) (z) :
    2 * D (γ 0) z ^ 2 + 2 * l ^ 2 ≤ D (γ 1) z ^ 2 + D (γ (-1)) z ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  obtain ⟨N, n, n0, n1⟩ := M.IsGeodesicDistanceProfile.flat I (L := fun s ↦ l⁻¹ * D (γ s) z)
    ⟨Z, _, z, γ, I.scale h _ (inv_pos.2 hFirstCoordinateCase), fun s a t b ↦ by simp only [g s a t b]; field_simp,
      fun _ ↦ rfl⟩
  have sq {a r} (hr : N a ≤ r) := pow_le_pow_left₀ (by simpa using I.nonneg n.1 a 0) hr 2
  have p := (normalized_plane_parallelogram n (0, -1) (1, 0)).ge.trans (add_le_add
    (sq (by simpa using n1 1 (by norm_num))) (sq (by simpa using n1 (-1) (by norm_num))))
  rw [n0, n.2.2] at p; field_simp at p; linarith
open Set in
/-- The sum of squared diagonal distances of a quadrilateral is at most the sum of its squared side distances. -/
lemma sq_diagonals_le_sum_sq_sides (x y v u) :
    D x v ^ 2 + D y u ^ 2 ≤ D x y ^ 2 + D v y ^ 2 + D v u ^ 2 + D x u ^ 2 := by
  have I := spec_has_geodesic_distance_xs K
  obtain ⟨W, E, i, m, hW, hi, m1, hAuxiliaryIdentity, -⟩ := I.sat h
  have nn := I.nonneg hW
  have hm : ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1,
      E (m x v r) (m x v r') = |r - r'| * D x v := fun r hr r' hr' ↦ by
    refine (hAuxiliaryIdentity x v r hr r' hr').antisymm ?_
    have a := (m1 x v r hr).1; have a' := (m1 x v r' hr').1
    rw [hi] at a a'
    rw [← abs_of_nonneg (I.nonneg h x v), ← abs_mul, abs_le]
    constructor <;> linarith [I.upperTriangularBound hW (i x) (m x v r) (m x v r'),
      I.upperTriangularBound hW (i x) (m x v r') (m x v r), I.comm hW (m x v r) (m x v r')]
  have k (z) : 2 * E (m x v (1 / 2)) (i z) ^ 2 + D x v ^ 2 / 2 ≤ D x z ^ 2 + D v z ^ 2 := by
    have e0 := pow_le_pow_left₀ (nn ..) (show E (m x v 0) (i z) ≤ D x z by
      linarith [I.upperTriangularBound hW (m x v 0) (i x) (i z), I.comm hW (m x v 0) (i x),
        (m1 x v 0 (by simp)).1, hi x z]) 2
    have e1 := pow_le_pow_left₀ (nn ..) (show E (m x v 1) (i z) ≤ D v z by
      linarith [I.upperTriangularBound hW (m x v 1) (i v) (i z), (m1 x v 1 (by simp)).2, hi v z]) 2
    rcases (I.nonneg h x v).eq_or_lt with hFirstCoordinateCase | hFirstCoordinateCase
    · have b r (hr : r ∈ Icc (0:ℝ) 1) := pow_le_pow_left₀ (nn ..)
        ((I.upperTriangularBound hW (m x v (1 / 2)) (m x v r) (i z)).trans_eq
          (by rw [hm _ (by norm_num) r hr, ← hFirstCoordinateCase, mul_zero, zero_add])) 2
      rw [← hFirstCoordinateCase]; linarith [b 0 (by simp), b 1 (by simp)]
    have b (c σ : ℝ) (e : |σ| = 1 / 4) (H : ∀ s ∈ Icc (-1:ℝ) 2, c + s * σ ∈ Icc (0:ℝ) 1) :=
      geodesic_midpoint_sq_distance_le hW (γ := fun s ↦ m x v (c + s * σ)) (l := D x v / 4) (by positivity)
        (fun s a t b ↦ by
          rw [hm _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, e]; ring) (i z)
    have val_table_size_le_pow := b (1 / 4) (1 / 4) (by norm_num) fun s a ↦ ⟨by linarith [a.1], by linarith [a.2]⟩
    have two_mul_denom_lt_pow := b (1 / 2) (1 / 4) (by norm_num) fun s a ↦ ⟨by linarith [a.1], by linarith [a.2]⟩
    have first_block_card_le_two_pow_time := b (3 / 4) (-(1 / 4)) (by norm_num) fun s a ↦ ⟨by linarith [a.2], by linarith [a.1]⟩
    norm_num at val_table_size_le_pow two_mul_denom_lt_pow first_block_card_le_two_pow_time ⊢; linarith
  have t := pow_le_pow_left₀ (nn ..) (I.upperTriangularBound hW (i y) (m x v (1 / 2)) (i u)) 2
  rw [hi, I.comm hW (i y)] at t
  linarith [k y, k u, sq_nonneg (E (m x v (1 / 2)) (i y) - E (m x v (1 / 2)) (i u))]
omit h

variable {L P Q Θ : Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype Q]
  [Fintype Θ]

end
end LiftedFiltration
end
end
