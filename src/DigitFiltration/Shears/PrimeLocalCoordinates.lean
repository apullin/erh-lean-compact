module

public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Projective.RationalSupportLimits

/-! Provides a coordinate-shear result for prime-local filtration geometry. -/

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears
open MetricCone DigitFiltrations Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section IsLocallyUniform
variable {R : Type} [CommRing R] [Fintype R] {E : σ → DigitSampleSpace → R}

theorem joint_uniform_add_left (hE : IsLocallyUniform fun ω δ ↦ E δ ω) (hSideCondition : α ≠ γ) {β} (hβ : IsUnit β) χ :
    IsLocallyUniform fun ω δ ↦ update E α (fun ω ↦ β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have hSourceCoordNeTarget := hSideCondition.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x ↦ update x α (↑u * x α + χ * x γ)
      invFun := fun y ↦ update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x ↦ funext fun δ ↦ by by_cases hδ : δ = α <;> simp [hδ, hSourceCoordNeTarget]
      right_inv := fun y ↦ funext fun δ ↦ by by_cases hδ : δ = α <;> simp [hδ, hSourceCoordNeTarget] }
  convert hE.comp (equal_fiber_sizes_of_equiv sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

end IsLocallyUniform

section PrimePowerCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}



end PrimePowerCoordinates

variable {p} [Fact p.Prime] [NeZero p] {n} {E : σ → DigitSampleSpace → ZMod (p ^ n)}


section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]



end Algebra

variable (hE : IsLocallyUniform fun ω δ ↦ E δ ω) (hSideCondition : α ≠ γ)
include hE hSideCondition



variable {W : DigitFiltrations.PrimeFiberFilteredSystem p} {η : ℝ} {Λ} (𝒥 : DigitFiltrations.DigitCombinationSystem W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}






end Shukta.PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears
