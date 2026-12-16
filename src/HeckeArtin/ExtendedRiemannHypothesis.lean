import HeckeArtin.ArtinTowerFactors
import HeckeArtin.RayCharacters
import HeckeArtin.DedekindFunctionalEquation
import ZeroFree.HalfPlaneTheorem

/-! Proves the Extended Riemann Hypothesis for the Dedekind zeta function of every number field. -/

namespace ZetaAndArtin.ExtendedRiemannResults

open NumberField IsDedekindDomain

/-- Proves the Extended Riemann Hypothesis for the Dedekind zeta functions of all number fields. -/
theorem dedekind_zeta_rh : DedekindZetaRiemannHypothesis :=
  erh_of_functional_eq_and_zero_free HeckeAnalysis.HeckeAnalyticTransfer.dedekind_zeta_functional_eq ShuktaAnalysis.dedekind_zeta_zero_free_above_half



end ZetaAndArtin.ExtendedRiemannResults
