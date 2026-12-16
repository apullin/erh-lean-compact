import Statements.ExtendedRiemannHypothesis
import ERH.HeckeArtin.ExtendedRiemannHypothesis

set_option autoImplicit false

namespace ExtendedRiemannHypothesis

/-- The internal statement proved in `ZetaAndArtin` is definitionally the published `Statement`. -/
theorem statement_eq_dedekind_zeta_rh : Statement = ZetaAndArtin.DedekindZetaRiemannHypothesis := rfl

/-- **The Extended Riemann Hypothesis** (GRH for Dedekind zeta functions): for every number field `F`,
`(s - 1) * ζ_F(s)` extends to an entire function all of whose zeros with `0 < re s` lie on `re s = 1/2`. -/
theorem extended_riemann_hypothesis : Statement :=
  ZetaAndArtin.ExtendedRiemannResults.dedekind_zeta_rh

end ExtendedRiemannHypothesis

/-- Backward-compatible alias for the published handle `w493061.w765667`. -/
theorem w493061.w765667 : ExtendedRiemannHypothesis.Statement := ExtendedRiemannHypothesis.extended_riemann_hypothesis
