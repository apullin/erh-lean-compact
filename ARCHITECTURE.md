# Architecture and Module Map (`r78`)

The `ERH` import cone (`3,707` scrambled `M#####.lean` shards) has been pruned and coalesced into `113` named modules (`3,830,828` tokens), organised as two Lake libraries: the standalone `Shukta` library (Mathlib-only) and the `ERH` library built on top of it, plus the `Statements` library. Chapters are listed in narrative order, modules within a chapter in dependency order.

## Chapters (narrative order; modules within a chapter in dependency order)

### `Shukta.TensorRestriction`: Finite tensor-restriction theory and the four-cycle tensor lower bound (the existence root).  (1 module)
- `Shukta.TensorRestriction.BinaryTensorSpectra`: Develops binary tensor restrictions and Walsh analysis, proves sorting correctness and bounded-congestion cube transport, and establishes geodesic extensions and four-cycle bounds for tensor spectra.

### `Shukta.RankedSubspace`: Ranked subspace systems: modular real rank, lattice operations, matrix images/preimages.  (1 module)
- `Shukta.RankedSubspace.RankedSubspaceRealizations`: Constructs ranked subspace prerealizations from finite matrix constraint derivations and proves relative rank formulas and rank preservation for associated graded maps.

### `Shukta.Filtration`: Entropy-indexed filtrations of partition inputs, Gaussian pair laws, CAT(0) geometry, valued filtrations.  (4 modules)
- `Shukta.Filtration.CatZeroSlopeGeometry`: Develops complete CAT(0) geometry and constructs joint slope measures for valued filtrations from valuations of intersecting steps.
- `Shukta.Filtration.FiltrationConvolution`: Expresses filtration distances and pairings through joint slope moments and proves opposite splitting, convolution preservation, associativity criteria, and moment bounds.
- `Shukta.Filtration.MeasuredFiltrationCells`: (no module docstring)
- `Shukta.Filtration.PartitionFiltrationGeometry`: Develops entropy and quantile geometry for supported partition filtrations, bounds matrix-span losses under chain projection, and proves product slope laws for independent sublattices.

### `Shukta.PolynomialFiltration`: Polynomial filtrations and coordinate products.  (6 modules)
- `Shukta.PolynomialFiltration.GradedSaturationPullbacks`: Graded saturations of polynomial filtrations and their pullbacks along multiplication maps.
- `Shukta.PolynomialFiltration.PolynomialDivisorFiltrations`: Constructs saturated polynomial filtrations from divisor constraints using coefficient pullbacks and opposite projectors, and proves asymptotic jet pairing formulas and Frobenius scaling.
- `Shukta.PolynomialFiltration.DivisorFiberConvolution`: Bounds ranks of generated polynomial fibers, identifies binary fiber steps with convolution, establishes tensor identities under multiplicative rank, and proves compatibility of divisor sections with ultralimits.
- `Shukta.PolynomialFiltration.ProjectiveFamilyCompletion`: (no module docstring)
- `Shukta.PolynomialFiltration.ProjectiveJetPairings`: Establishes projective and Frobenius action formulas, proves supermodularity for local pairing minus degree, and bounds node evaluations and section ranks via finite jet profiles.
- `Shukta.PolynomialFiltration.LocalGaussianFiltrations`: Extends cell specialization to completed families, gives simultaneous measurable flat realizations, and proves purity, Gaussian tail rank formulas, and homogeneous shift defects for local limits.

### `Shukta.Valuation`: Prime-local valuations, saturations, local index defects, routing and compression.  (9 modules)
- `Shukta.Valuation.GaussianFiltrationRealizations`: Constructs Gaussian pair realizations and isometric filtration actions, proves saturation and degree formulas, and realizes shift profiles with interval lifts over integers, rationals, and prime fields.
- `Shukta.Valuation.TranslationSignPresentations`: Bounds restricted kernel ranks and truncation errors using finite exponent quotients and constructs translation-invariant sign presentations by tagged consistency, counting, compaction, and lookup.
- `Shukta.Valuation.TranslationRoutingObstructions`: Factors translation products through guarded edge constraints, bounds packed routing costs, and uses capped status decompositions to obstruct accurate low-rank approximations to half the identity.
- `Shukta.Valuation.FourCycleFactorizations`: (no module docstring)
- `Shukta.Valuation.SparseCubeRouting`: (no module docstring)
- `Shukta.Valuation.RankTaggedKernels`: Pairs active sources with target slots using rank tags, factors bucket kernels into selected row evaluations, and proves bounded routing under aggregate fiber caps.
- `Shukta.Valuation.BalancedRoutingProfiles`: (no module docstring)
- `Shukta.Valuation.SplicedPairingReductions`: Transfers four-cycle factors to spliced layouts and uses scale-class compression and cut-rank bounds to reduce grouped pairings and amplify width in three steps.
- `Shukta.Valuation.BinaryRoutingAmplification`: Encodes grouped pairings in colored binary layouts, amplifies batch width through sorting and involution checks, and derives level-extending valuation tables from cube transport and incompressibility.

### `Shukta.TensorValuation`: Tensor valuations and their spectral / logarithmic structure.  (14 modules)
- `Shukta.TensorValuation.GraphIntegralRestrictions`: (no module docstring)
- `Shukta.TensorValuation.ConstrainedSpectralPoints`: (no module docstring)
- `Shukta.TensorValuation.ApproximateTensorRestrictions`: Constructs logarithmic spectral valuations, characterizes asymptotic approximate restriction by realizing valuations, and derives dyadic four-cycle and permutation bounds from four-point inequalities and translation expansion.
- `Shukta.TensorValuation.TensorTangentFlats`: Constructs homogeneous tangent flats by rescaling, proves their compactness and strip geometry, and develops parameterized tensor valuations through planar support integrals and fiber contraction.
- `Shukta.TensorValuation.GaussianMatrixLaws`: Realizes tagged matrix values in primal and dual lattices, constructs filtered matrix ranks through ultraproducts, and identifies single and joint directional spectral laws as Gaussian.
- `Shukta.TensorValuation.GaussianSpanGeometry`: Computes Gaussian tail intersection ranks and Gram pairings from relative matrix spans, extends tensor rank multiplicativity, and constructs distance-constrained geodesic valuation extensions.
- `Shukta.TensorValuation.GridValuationObstructions`: Transfers grid restrictions to valuation obstructions using Euclidean squares and corrected mirror tensors, identifies flat growth with semiperimeter, and proves weighted polynomial reduction bounds.
- `Shukta.TensorValuation.ConvexFiberMinimization`: Minimizes total semiperimeter among compatible valuation realizations over compact convex fibers and controls its variation using separated exposed points and measurable support selectors.
- `Shukta.TensorValuation.EquivariantTensorLabels`: (no module docstring)
- `Shukta.TensorValuation.PrimeDefectEntropy`: Constructs stabilized prime defect functionals and uses oriented presentations and transport subgradients from near-maximal tensor layers to bound weighted defects and centered gaps by entropy.
- `Shukta.TensorValuation.PrimeTransportFunctionals`: Constructs prime breakpoint limits and additive transport heights, transfers degree and defect estimates to weighted tensors through ultralimits, and proves the four-cycle tensor approximation obstruction.
- `Shukta.TensorValuation.MatrixUltralimitProducts`: Constructs scalar-compatible matrix ultralimits from placewise reductions and proves exponential comparison bounds for conditional and Kronecker products and deterministic copy pairings.
- `Shukta.TensorValuation.FiltrationMatrixRealization`: Bounds leave-one-out contractions by copy pairings and selector costs, constructs fixed-support product-coordinate limits, and realizes filtration matrices by discrete weighted tensors at essential levels.
- `Shukta.TensorValuation.CoprimeTriplePairings`: Proves Gaussian amplification bounds and combines projective heights, prime-local matrix defects, and jet deficits into telescoping degree and pairing estimates for coprime additive triples.

### `Shukta.DigitFiltration`: Digit filtrations, profiles, equivariance, Gaussian moment bounds and the analytic profile machinery.  (25 modules)
- `Shukta.DigitFiltration.EquivariantProjectiveGeometry`: Constructs finitary equivariant actions and projective vector and covector realizations, and proves incidence identities, local jet midpoint bounds, and quartic smoothing estimates.
- `Shukta.DigitFiltration.ProjectiveCoordinateGradings`: Coordinate subspaces, integer gradings from complementary cuts, and vector-covector realizations of projective digit systems.
- `Shukta.DigitFiltration.ProjectiveRealizationClosure`: (no module docstring)
- `Shukta.DigitFiltration.ProjectivePolynomialSections`: Develops graded root operators and regular specialization for polynomial special linear representations, and characterizes optimal projective directions through section determinants, degrees, and node multiplicities.
- `Shukta.DigitFiltration.ProjectiveDivisorConvolution`: Constructs indexed projective convolution from normalized divisor evaluations, proves its degree, slope law, shift, and Frobenius identities, and reconstructs rational families through finite divisor approximation.
- `Shukta.DigitFiltration.ProjectiveKernelConvolutions`: Constructs equivariant ranked ultralimits and shifted kernel pairs, computes off-diagonal and mixed-line convolutions, and derives sharp three-point norm and degree comparisons from common slope witnesses.
- `Shukta.DigitFiltration.FlatConfigurationOrder`: (no module docstring)
- `Shukta.DigitFiltration.ProjectiveRoundingEnergy`: Represents star evaluations by prime-scale rounding, recovers measures from rounding energies, and extends plane norm inequalities to convolution while constructing split opposite filtrations.
- `Shukta.DigitFiltration.ProjectiveLineNorms`: Line coordinates and plane norm limits for projective digit filtrations.
- `Shukta.DigitFiltration.OrthogonalDigitDecompositions`: Proves exact orthogonal splitting at zero energy defect, constructs independent digit samplers, and establishes barycenter convergence and stabilizer projection identities.
- `Shukta.DigitFiltration.PrimePowerProjectiveGeometry`: Develops common-ray distances and prime-power digit actions, constructs flat cones from compatible opposite families, and proves slice rank and ternary jet estimates.
- `Shukta.DigitFiltration.ProjectiveModelDecompositions`: Proves second-moment bounds for projective pencils, constructs split models and exact functionals by direct limits and extensions, and expands weighted fiber convolutions and partition complements.
- `Shukta.DigitFiltration.WeightedDigitReplication`: Constructs weighted line and hyperplane models on uniform digit frames, transports and rescales independent copies, and proves Gaussian moment bounds and preservation of normalized matrix ranks.
- `Shukta.DigitFiltration.PrimePowerDigitShears`: Identifies the logarithmic digit measure, proves Gaussian moment bounds, and uses prime-power window filtrations and signed basis models to compare shears with carryless combinations.
- `Shukta.DigitFiltration.ShearMatchedResidueLifts`: Proves span invariance of constant-mass filtrations, characterizes shear compatibility, and constructs basis-independent residue submodule and dual kernel lifts with isometric comparison maps.
- `Shukta.DigitFiltration.SuccessorFiltrationLifts`: (no module docstring)
- `Shukta.DigitFiltration.LiftedProjectivePairs`: (no module docstring)
- `Shukta.DigitFiltration.PlaneWindowFourierPairings`: Compares lifted plane convolutions with special-fiber window models, bounds window distances and interpolation errors, and identifies prime-field projective convolution with a real Fourier kernel.
- `Shukta.DigitFiltration.PrimePowerWindowComparisons`: Constructs finite comparison frames for prime-power lifts, proves a successor shear identity, and approximates supported weights by disjoint geometric windows with paired filtration bounds.
- `Shukta.DigitFiltration.DigitWindowTowerLimits`: Constructs small-bias digit window towers with logarithmic overlap pairings and proves twisted node pullback formulas, rational existence, and interpolation and trimming bounds for interlaced profiles.
- `Shukta.DigitFiltration.QuarticDigitBoxEstimates`: Bounds quartic tile and residue tower approximations, establishes order and product formulas for flat digit boxes, and identifies truncation and shifted projection with profile operations.
- `Shukta.DigitFiltration.FractionalProjectiveSteps`: Computes fractional step pairings and Fourier evaluations, identifies weighted profile sums with convolution, and bounds logarithmic pairing and theta-step errors under swaps and shears.
- `Shukta.DigitFiltration.ShearedFourierStepKernels`: Computes adapted overlap pairings, bounds splitting and balanced shift energies using mismatch probabilities, and controls normalized Fourier kernels and lifted shear midpoints through clipped profiles.
- `Shukta.DigitFiltration.PrimePowerShearEdges`: (no module docstring)
- `Shukta.DigitFiltration.FourierProfileDerivativeBounds`: Approximates sheared Fourier kernels by finite digit partitions, decomposes profiles into weighted steps and residual gaps, and proves pairing and derivative bounds with explicit errors.

### `Shukta.Ultraproduct`: Ultralimits and the Gaussianising tower m → m′ → P → Z → A.  (3 modules)
- `Shukta.Ultraproduct.TightFiltrationUltralimits`: (no module docstring)
- `Shukta.Ultraproduct.RankedSystemUltraproducts`: (no module docstring)
- `Shukta.Ultraproduct.BinaryPartitionGaussianLimits`: Approximates finite-alphabet partitions by binary blocks, bounds local valuations through shift defects and saturation, and proves a bivariate Gaussian limit for vanishing-weight sums.

### `Shukta.ShuktaDegree`: Arakelov-type Shukta degrees and the nine uniform estimates (constant 2000).  (4 modules)
- `Shukta.ShuktaDegree.ShiftedLatticeDegrees`: (no module docstring)
- `Shukta.ShuktaDegree.PrimeFieldElimination`: Constructs power-invariant Gaussian ultralimits by Følner replication and develops prime-field reductions, determinant defect bounds, weighted rank entropy estimates, and projection certificates for elimination.
- `Shukta.ShuktaDegree.AdditiveDegreeRelations`: Constructs an adelic degree from invariant additive relations, bounds repeated matrix split gains by generator entropy, and proves finite jet bounds for node evaluations.
- `Shukta.ShuktaDegree.MatrixDefectPresentations`: Bounds rational matrix defects and accumulated node evaluation losses, and constructs bounded dyadic presentations from Laurent monomials, local signs, and indicator splits.

### `ERH.NumberFieldTransfer`: Restriction of scalars to Galois number fields; node families and pairings.  (16 modules)
- `ERH.NumberFieldTransfer.IntegralNodeCoordinateMatrices`: Represents node constraints by integral symmetric-power matrices with archimedean entry bounds, and constructs restriction-of-scalars, Galois action, and residue evaluation matrices in integral coordinates.
- `ERH.NumberFieldTransfer.ScalarStableBlockRanks`: Private copies of the local matrix-defect lemmas formerly in `Shukta.ShuktaDegree.Elimination.LocalMatrixDefects` (deleted upstream): the local index of a nonsingular integer matrix on the base lattice is the `ℓ`-adic valuation of its determinant.
- `ERH.NumberFieldTransfer.PrimeComponentDegrees`: Constructs prime-local components using approximate idempotents, bounds node pullback degrees by coefficient houses, and derives indicator scales from quadratic theta contraction.
- `ERH.NumberFieldTransfer.NodeReductionRankLoss`: (no module docstring)
- `ERH.NumberFieldTransfer.NodeLevelTransitions`: (no module docstring)
- `ERH.NumberFieldTransfer.InvariantFiltrationDecomposition`: (no module docstring)
- `ERH.NumberFieldTransfer.BasisResidueDecoding`: (no module docstring)
- `ERH.NumberFieldTransfer.LocalShearIsometries`: (no module docstring)
- `ERH.NumberFieldTransfer.DivisorResidueReduction`: (no module docstring)
- `ERH.NumberFieldTransfer.RoundedFrobeniusModuli`: (no module docstring)
- `ERH.NumberFieldTransfer.RandomizedRadixLifts`: (no module docstring)
- `ERH.NumberFieldTransfer.ResidueTowerKernels`: (no module docstring)
- `ERH.NumberFieldTransfer.ResidueTowerCapacity`: (no module docstring)
- `ERH.NumberFieldTransfer.SampledShearGraphBounds`: Constructs sampled shear graphs from integral residue nodes and proves kernel norm, random tuple failure, approximation, and prime-system mixing bounds.
- `ERH.NumberFieldTransfer.GaloisNodePairings`: Extends integral Galois node configurations at finite points and infinity and proves global pairing lower bounds, convolution norm bounds, and Fourier interpolation estimates.
- `ERH.NumberFieldTransfer.DivisorInterpolationBounds`: (no module docstring)

### `ERH.Amplification`: Amplification, split-prime windows, Frobenius/Galois budgets and projective nodes.  (18 modules)
- `ERH.Amplification.NodeInterpolationScales`: (no module docstring)
- `ERH.Amplification.ThetaQuadraticContraction`: (no module docstring)
- `ERH.Amplification.SplitPrimeSampling`: Controls translated sampling boxes and their entropy errors, constructs short split-prime clusters with bounded generators and logarithmic mass, and proves interval node comparisons for interlaced profiles.
- `ERH.Amplification.NodePairingErrorBounds`: Bounds summed node pairings by profile gap energy, controls gains from inserted nodes, and estimates theta-step and prime-window trimming errors under shear and modular coupling.
- `ERH.Amplification.QuarticTileDepthBounds`: Bounds tiled profiles by the quartic kernel and uses centered filtration comparisons and integral Vandermonde constructions to bound truncated depth integrals by prime-place pairings.
- `ERH.Amplification.PrimeWindowApproximation`: Develops square-root modulus iteration and snapped grids, estimates shifted-step profiles and prime interval mass, and constructs rational box approximations with controlled reduction errors.
- `ERH.Amplification.GaloisThetaWitnesses`: Constructs Galois-indexed digit reductions and paired theta witnesses and proves that convolution and scaling yield single-coordinate valuation table estimates.
- `ERH.Amplification.SmoothedBumpApproximation`: Lifts theta indicators through square-root modulus shear amplification and uses a three-node degree estimate to prove the approximation bound for a rescaled smoothed bump.
- `ERH.Amplification.TiledWindowEntries`: (no module docstring)
- `ERH.Amplification.TiledProfileApproximation`: (no module docstring)
- `ERH.Amplification.ShiftedStepPairings`: Constructs two-stage shifted step lifts, transfers norm and entropy estimates through modular decompositions, and bounds projective pairings below by logarithmic valuations up to approximation error.
- `ERH.Amplification.TwistedCarryPairingBounds`: Bounds global convolution distances using finite projective probes and controls local pairings through uniform twisted carry couplings, mismatch probabilities, and quotient-box errors.
- `ERH.Amplification.StepBoxShearPaths`: (no module docstring)
- `ERH.Amplification.FrobeniusStageRealizations`: (no module docstring)
- `ERH.Amplification.ResidueSpliceModuli`: (no module docstring)
- `ERH.Amplification.FrobeniusProjectiveDerivativeBounds`: Compares tiled and twisted Frobenius digit reductions and proves projective derivative and inserted-node pairing bounds with interpolation, entropy, and shear coupling errors.
- `ERH.Amplification.DivisorResidueSlopeBounds`: (no module docstring)
- `ERH.Amplification.FrobeniusShiftPairingBounds`: Bounds Frobenius shift and place pairings and controls coordinate profile masses by reduced splice pairings using independent modular shear updates.

### `ERH.Chebotarev`: Chebotarev-type grid bookkeeping.  (1 module)
- `ERH.Chebotarev.WeightedChebotarevEstimates`: Constructs split-prime residue towers, uses replicated digit witnesses to bound prime-weighted pairings, and deduces the asymptotic Chebotarev grid estimate with scale-rounding error.

### `ERH.PrimeEstimate`: The one-sided prime estimate with error O(x^{-δ}) and the zero-free half-plane predicate.  (3 modules)
- `ERH.PrimeEstimate.QuarticPrimeDiscrepancy`: (no module docstring)
- `ERH.PrimeEstimate.QuarticWindowDiscretization`: Constructs node interpolation bases, compares supported entropy integrals with box profiles, and approximates quartic depth integrals by padded counts with controlled tiled-window errors.
- `ERH.PrimeEstimate.QuarticDepthIntegrals`: Truncated depth integrals of the quartic kernel with small-prime and logarithmic cutoff errors, and the Artin tower character indexing and inverse completion factors.

### `ERH.ZeroFree`: Landau/Laplace analytic bootstrap: zero-free half-plane Re s > 1/2 for (s−1)ζ_K.  (2 modules)
- `ERH.ZeroFree.FrobeniusZeroFreeCriterion`: Relates smoothed prime discrepancies to Laplace transforms and uses Frobenius grid estimates to continue weighted prime series and deduce Dedekind zeta zero-freeness.
- `ERH.ZeroFree.DedekindZetaZeroFreeness`: (no module docstring)

### `ERH.HeckeArtin`: Hecke characters, theta/Mellin machinery, Artin towers, the Dedekind functional equation and ERH.  (3 modules)
- `ERH.HeckeArtin.HeckeRayCharacters`: (no module docstring)
- `ERH.HeckeArtin.HeckeThetaContinuation`: Defines Hecke ray L-functions and Frobenius Dirichlet data, proves Poisson summation on fractional ideals, and uses unit-averaged theta Mellin transforms to continue regularized cone series.
- `ERH.HeckeArtin.ExtendedRiemannHypothesis`: (no module docstring)

### `Statements`: the published statement and its proof  (2 modules)
- `Statements.ExtendedRiemannHypothesis`: the published statement (byte-identical).
- `Statements.ExtendedRiemannHypothesisProvedB`: `extended_riemann_hypothesis` and the alias `w493061.w765667`.
