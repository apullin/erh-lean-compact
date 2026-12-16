module

public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Projective.RationalSupportLimits

/-! Provides a coordinate-shear result for prime-local filtration geometry. -/

public section

namespace Shukta.PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears
open DigitFiltrations DigitProbabilityLemmas Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {R : Type} [CommRing R] [Fintype R] {E : σ → DigitSampleSpace → R}

theorem joint_uniform_add_left (hE : IsLocallyUniform fun ω δ ↦ E δ ω) (hSideCondition : α ≠ γ) {β} (hβ : IsUnit β) χ :
    IsLocallyUniform fun ω δ ↦ update E α (fun ω ↦ β * E α ω + χ * E γ ω) δ ω := by
  -- the shear `x ↦ update x α (β * x α + χ * x γ)` has a left inverse, so it is a bijection of the finite type `σ → R`
  convert locally_uniform_comp_equiv hE (.ofLeftInverseOfCardLE le_rfl
    (fun x ↦ update x α (β * x α + χ * x γ)) (fun y ↦ update y α (hβ.unit⁻¹ * (y α - χ * y γ)))
    fun _ ↦ by simp [← mul_assoc, hSideCondition.symm])
  simp [update_apply, ite_apply]
