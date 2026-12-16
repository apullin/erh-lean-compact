# Architecture and Module Map (`r38`)

The `ERH` import cone (`3,707` scrambled `M#####.lean` shards) has been pruned and coalesced into `299` named modules (`4,854,885` tokens) across 16 mathematical chapters in dependency order.

## Chapters (narrative order; modules within an area in dependency order)

### `TensorRestriction`: Finite tensor-restriction theory and the four-cycle tensor lower bound (the existence root; Q-lib, autoImplicit).  (8 modules)
- `TensorRestriction.Spectral.ValuationFoundations`: Introduces finite-alphabet tensors, spectral restrictions, Walsh characters, and the cone of tensor valuations.
- `TensorRestriction.Combinatorics.InteractionEncoding`: Controls finite coordinate expansions and encodes ordinary and exceptional interactions, endpoint permutations, and comparator consistency.
- `TensorRestriction.Binary.GroundField`: Introduces the field notation used for binary coordinates.
- `TensorRestriction.Binary.DigitEncoding`: Defines little-endian conversions between natural numbers and field-bit vectors and characterizes functions of a single bit.
- `TensorRestriction.Combinatorics.SortingNetworks`: Proves correctness of binary sorting networks, constructs quadratic equal-key consistency tests, and develops Fourier estimates on binary cubes.
- `TensorRestriction.Spectral.GeodesicDistanceSpectrum`: Develops weighted coefficient factorizations and proves that the tensor distance spectrum admits geodesic extensions and satisfies four-cycle bounds.
- `TensorRestriction.Combinatorics.CubeTransport`: Constructs bounded-congestion cube transport from translation averages that contract squared deviations from the global mean.
- `TensorRestriction.Spectral.GeodesicParameters`: Provides auxiliary results for parametrized geodesics in tensor metric geometry.

### `RankedSubspace`: Ranked subspace systems: modular real rank, lattice operations, matrix images/preimages.  (7 modules)
- `RankedSubspace.ConstraintRealization`: Builds ranked subspace prerealizations from finite derivations involving formal constraint nodes and matrix operations.
- `RankedSubspace.GradedSubquotients`: Develops admissible endomorphisms, relative ranks of subquotients, and rank-preserving associated graded maps for finite chains.
- `RankedSubspace.ChainProjection`: Bounds matrix-span rank loss under projection to a chain and proves equality when the input subspaces lie on the same side of every chain node.
- `RankedSubspace.IndependentSublattices`: Controls chain-projection degree errors and proves product slope laws and convolution identities for independent sublattices.
- `RankedSubspace.FilteredSymmetries`: Develops isometric group actions on filtered subspace systems and describes the generated subspaces and Gaussian ranks of realized steps.
- `RankedSubspace.ClosedCorrespondence`: Extends generator isometries to closed subspaces and introduces abstract shift profiles for realizing complete ranked systems.
- `RankedSubspace.Tensor.IntervalMaps`: Develops rank-contracting interval maps, bounds quotient errors in filtration operations, and proves tensor identities under multiplicative rank.

### `Filtration`: Entropy-indexed filtrations of partition inputs, Gaussian pair laws, CAT(0) geometry, valued filtrations.  (10 modules)
- `Filtration.Geometry.CatZeroSpaces`: Develops complete CAT(0) geometry, including geodesic interpolation, convexity, four-point inequalities, and equality cases.
- `Filtration.Valued.SlopeMeasures`: Constructs valued filtrations, their reindexings, and joint slope measures from the valuations of intersecting steps.
- `Filtration.Valued.ConvolutionMetric`: Expresses filtration distances and convolution through joint slope moments and introduces opposite filtrations and split lattice elements.
- `Filtration.Valued.OppositePairings`: Develops unit-step pairing formulas, characterizes splitting along opposite filtrations, and proves convolution preservation for valuation-preserving maps.
- `Filtration.Valued.StepComparisons`: Derives convolution and slope-law comparisons from step inclusions and first-moment bounds, including stability under limits.
- `Filtration.Valued.ConvolutionMoments`: Proves convolution recognition and associativity criteria and transfers moment bounds through positive-part inequalities.
- `Filtration.Valued.MeasuredCells`: Realizes compatible opposite filtrations in common measured cells via Stone space and develops the geometry of shifted valued lattices.
- `Filtration.Partition.EntropyInputs`: Introduces supported partition filtrations and Shannon entropy profiles alongside the shifted lattice degree defects used by matrix inputs.
- `Filtration.Partition.QuantileGeometry`: Develops support-independent quantile inner products, norm-preserving replication, and matrix presentations of filtered subspaces.
- `Filtration.Partition.GaussianPairLaws`: Builds Gaussian realizations from joint pair laws and relates covariance, convolution, degree, and entropy independence.

### `PolynomialFiltration`: Polynomial filtrations and coordinate products.  (11 modules)
- `PolynomialFiltration.MultiplicationPullbacks`: Represents polynomial multiplication by coefficient matrices and proves filtration pullback formulas for products of linear forms.
- `PolynomialFiltration.GradedSaturation`: Constructs saturated graded families and relates coefficient ranks to point evaluations, jet fibers, and degree defects.
- `PolynomialFiltration.OppositeProjectors`: Builds complementary idempotents for opposite integral filtration steps and bounds endomorphism images by their graded support.
- `PolynomialFiltration.DivisorData`: Defines integral opposite gradings, finite graded family filtrations, jet pairings, and local filtration data on projective divisors.
- `PolynomialFiltration.DivisorGeneration`: Constructs saturated families from divisor constraints and establishes asymptotic jet pairings and their Frobenius scaling.
- `PolynomialFiltration.GeneratedPairings`: Controls ranks and pairings of generated polynomial bundles and identifies their binary fiber construction with filtration convolution.
- `PolynomialFiltration.SectionUltralimits`: Proves that divisor sections and fiber steps commute with compatible ultralimits and develops matrix maps on chain residues.
- `PolynomialFiltration.FamilyCompletion`: Controls cell specialization and completes finite-degree projective families under uniform approximation.
- `PolynomialFiltration.CompletedActions`: Develops projective and Frobenius actions on completed families and transfers level degree and pairing estimates to their filtrations.
- `PolynomialFiltration.CellSpecialization`: Extends cell specialization to completed families by valuation-preserving maps and constructs simultaneous measurable flat representations for compatible opposite families.
- `PolynomialFiltration.TwistedFramePullbacks`: Computes pullbacks of twisted node frames under powers of their own linear factors and products of transverse factors.

### `Valuation`: Prime-local valuations, saturations, local index defects, routing and compression.  (23 modules)
- `Valuation.Local.Saturation`: Constructs saturation from asymptotic shift slopes and proves its modularity, rank-nullity, and degree integral formulas.
- `Valuation.Local.ShiftProfileRealization`: Realizes abstract shift profiles in regular shifted lattices and develops relative-rank formulas for their generators and quotient towers.
- `Valuation.Local.IntervalLifts`: Embeds regular shifted lattices in closed systems and lifts their unit interval subquotients over the integers, rationals, and prime fields.
- `Valuation.Local.DominatedRealizations`: Realizes dominated local matrix valuations in shifted lattices and constructs filtered elements representing partition inputs.
- `Valuation.Local.GaussianStepPurity`: Proves purity and Gaussian tail ranks for limiting local steps and transfers valuation homogeneity to their shift defects.
- `Valuation.Local.PrimePlaceData`: Constructs prime-local realizations with global saturation ranks and bounds finite prime sums of cutoff defects by transport entropy.
- `Valuation.Local.PrimeFieldReduction`: Composes prime localization with residue-field reduction to construct Shukta reduction data over the prime field.
- `Valuation.Dyadic.LaurentEncoding`: Defines Laurent valuation monomials, restricted dyadic evaluation, and three-state indicator splits with support, norm, and divisibility bounds.
- `Valuation.Dyadic.LocalPresentations`: Represents functions by bounded sums of products of local sign and valuation relations and constructs binary comparison and gating presentations.
- `Valuation.Dyadic.ContractionRankBounds`: Bounds ranks of restricted valuation kernels using finite exponent quotients, controls split truncation errors, and develops transfer-chain norm estimates.
- `Valuation.Dyadic.StatusDecompositions`: Develops capped status decompositions and combines low-rank comparisons to rule out sufficiently accurate approximations to half the identity.
- `Valuation.Circuits.UniversalPresentations`: Constructs a programmable translation-invariant sign presentation using tagged consistency, binary counting, stable compaction, and batched lookup.
- `Valuation.Circuits.TranslationRouting`: Factors translation products into guarded edge constraints and bounds the costs of routing port equalities through packed auxiliary slots.
- `Valuation.Circuits.FourCycleFactors`: Converts block gadgets into bounded four-cycle factors and encodes term classes and exceptional statuses within valuation tables.
- `Valuation.Routing.ActiveSupportCompression`: Uses bounded hash families and partial matchings to compress sparse active cube supports and transfer their payloads.
- `Valuation.Routing.RankTags`: Uses rank tags to pair active sources with target slots and factor the resulting bucket kernel into selected row evaluations.
- `Valuation.Routing.CappedKernelProducts`: Constructs bounded rank-routing circuits under aggregate fiber caps and encodes valuation expressions as signed digit monomial sums.
- `Valuation.Routing.BalancedProfiles`: Constructs bounded routing profiles by balancing encoded row classes and verifies their slot and payload constraints with bounded circuits.
- `Valuation.Routing.SplicedStatusTransfer`: Transfers four-cycle factors to spliced layouts using status masks, wrapped slot assignments, and permutation pairing checks.
- `Valuation.Routing.GroupedPairingReduction`: Reduces grouped pairings by scale-class compression and cut-rank bounds and proves a three-step width amplification result.
- `Valuation.Routing.GeodesicSlotMatching`: Reduces grouped pairings to colored binary layouts and expresses payload matching through two stages of shifted routing addresses.
- `Valuation.Routing.BatchWidthAmplification`: Constructs sorting and involution checks for batch reductions and amplifies table widths by recurring on smaller row exponents.
- `Valuation.Circuits.LevelExtension`: Derives weak valuation reduction from cube transport and constructs level-extending valuation tables and gadgets from incompressibility hypotheses.

### `TensorValuation`: Tensor valuations and their spectral / logarithmic structure.  (36 modules)
- `TensorValuation.Graph.IntegralRestrictions`: Develops graph tensor restrictions, grid contractions, four-cycle sign factorizations, and bounded sums of restrictions.
- `TensorValuation.Spectral.LogarithmicValuation`: Relates placed spectral points to logarithmic tensor valuations and bounds the valuation of grid contractions by their placed cell costs.
- `TensorValuation.Spectral.ConstrainedSpectralPoints`: Constructs spectral points satisfying prescribed comparison bounds from multiplicatively closed families of weighted tensors.
- `TensorValuation.Obstructions.ApproximationDuality`: Extends tensor valuations under weighted pullback bounds and characterizes asymptotic approximate restriction using realizing valuations and four-point comparisons.
- `TensorValuation.Obstructions.CycleAndPermutationBounds`: Derives dyadic four-cycle decompositions and permutation tensor approximations from four-point inequalities and expansion of binary cube translations.
- `TensorValuation.Geometry.HomogeneousTangentFlats`: Constructs homogeneous tangent flats by rescaling and develops compactness, minimality, and Euclidean strip geometry for tensor valuations.
- `TensorValuation.Geometry.GeodesicExtensions`: Extends tensor valuations to geodesic spaces with distance constraints and constructs realizing flats from slope and cross configurations.
- `TensorValuation.Geometry.ValuationSquares`: Proves Euclidean interpolation identities for valuation squares, constructs geodesic ultralimits, and transfers grid restriction bounds to valuation obstructions.
- `TensorValuation.Grid.MirrorSourceBounds`: Bounds grid profile valuations by displacement and alphabet costs and estimates the mirror source using boundary contributions and corner diagonals.
- `TensorValuation.Grid.MirrorAmplification`: Uses diagonally corrected grid profiles and controlled tensor-power approximations to prove mirror reduction and Diophantine valuation bounds.
- `TensorValuation.Obstructions.FourCycleLowerBound`: Derives the tensor approximation obstruction by contradiction from the valuation incompressibility and grid reduction results.
- `TensorValuation.Convex.ParameterizedValuations`: Defines planar support integrals and parameterized tensor valuations with specialization, label attachment, and fiber contraction.
- `TensorValuation.Gaussian.OrderedMatrixValues`: Introduces tagged ordered matrix values and their relative-rank realizations and estimates balanced word counts for disjoint partition supports.
- `TensorValuation.Gaussian.LatticeRealization`: Transfers Gaussian scalar matrix values to primal and dual lattices and proves symmetric shifted bounds for generators and constraints.
- `TensorValuation.Gaussian.MatrixPresentations`: Approximates generators by directional layers and constructs filtered matrix rank from augmented presentation values, with realization via ultraproducts.
- `TensorValuation.Gaussian.DirectionalLaws`: Computes directional layer ranks through exponential integrals and identifies the resulting single and joint spectral laws as Gaussian.
- `TensorValuation.Gaussian.RelativeSpanGeometry`: Reads matrix spans modulo a base subspace and derives Gaussian tail intersection ranks and filtration Gram pairings.
- `TensorValuation.Gaussian.PartitionMatrixLaws`: Constructs common partition chains for compatible inputs and extends multiplicative tensor rank from generator tests to the generated subspaces.
- `TensorValuation.Geometry.PlanarPerimeter`: Approximates planar support functions by enclosing polygons and identifies flat growth with support semiperimeter to obtain an extremal flat.
- `TensorValuation.Convex.WeightedReductions`: Develops weighted tensor valuations under integral polynomial reductions and proves graded power and log-sum-exp bounds.
- `TensorValuation.Convex.FiberMinimization`: Constructs compatible valuation realizations over compact convex fibers and minimizes total semiperimeter while preserving the required value bound.
- `TensorValuation.Convex.ExposedPointTransport`: Selects separated exposed-point samples and uses measurable pairs of support maximizers to bound semiperimeter changes under transport.
- `TensorValuation.Defects.EquivariantLabels`: Controls equivariant label attachment, diagonal replication, and setoid refinements through geometric spread and logarithmic support.
- `TensorValuation.Defects.AdelicPrimeBounds`: Constructs stabilized prime defect functionals and bounds their logarithmically weighted sums using oriented tensor presentations and entropy.
- `TensorValuation.Defects.LayerTransport`: Uses near-maximal tensor-power layers to construct supported transport subgradients and bound centered prime gaps by conditional entropy.
- `TensorValuation.Defects.PrimeLimitFunctionals`: Constructs prime breakpoint limit functionals and transfers conditional entropy estimates to their adelic gaps.
- `TensorValuation.Defects.TransportHeight`: Defines admissible filtration scale classes and expresses finite prime bounds as inequalities on additive transport heights.
- `TensorValuation.Defects.AdditiveMinorants`: Transfers comparisons of admissible joins to additive lifts on scale classes and proves that these lifts inherit prime defect bounds.
- `TensorValuation.Transfer.WeightedTensors`: Transfers finite degree and prime defect estimates through exhaustive ultralimits and defines weighted tensors and placewise transfer kernels.
- `TensorValuation.Transfer.MatrixUltralimits`: Develops placewise reductions and exponential matrix comparison bounds and constructs scalar-compatible matrix transfer ultralimits.
- `TensorValuation.Transfer.DeterministicProducts`: Bounds conditional and Kronecker transfer products and uses local readers and deterministic copies to control filtration pairings.
- `TensorValuation.Transfer.ProductCoordinateModels`: Constructs fixed-support transfer limits and evaluates product-coordinate copy pairings through four-point place measures.
- `TensorValuation.Transfer.RealizationLemmas`: Provides auxiliary transfer results used in discrete filtration matrix realization.
- `TensorValuation.Transfer.DiscreteMatrixRealization`: Constructs discrete weighted tensors for filtration matrices and compares their exponential values with pairings at essential levels.
- `TensorValuation.Transfer.LeaveOneOutBounds`: Controls leave-one-out contraction values by copy pairings, convex interpolation, and the costs of moving or copying selector labels.
- `TensorValuation.Transfer.GaussianAmplification`: Proves Gaussian limits for scaled transfer pairings and derives lower and upper bounds for centered tensor amplification.

### `DigitFiltration`: Digit filtrations, profiles, equivariance and Gaussian moment bounds.  (92 modules)
- `DigitFiltration.Equivariance.RankedActions`: Develops equivariant ranked morphisms and extensions, filtration parallelism, and centers of sequences with swap symmetry.
- `DigitFiltration.Equivariance.LinearFrames`: Constructs finitary automorphisms realizing biorthogonal frames and projective triples and transports them along coordinate embeddings.
- `DigitFiltration.Projective.VectorCovectorRealization`: Defines primal and dual digit realizations and proves their incidence pairings and opposite-pair identities on biorthogonal frames.
- `DigitFiltration.Equivariance.IncidentPairs`: Shows that a finitary automorphism carries the standard vector and covector to any normalized incident pair.
- `DigitFiltration.Projective.RealizationOperations`: Proves that compatible projective digit realizations are preserved by convolution, scaling, duality, reindexing, and opposite-preserving maps.
- `DigitFiltration.Projective.PolynomialSL2`: Constructs scalar extensions of polynomial special linear representations and proves that regular specialization preserves invariant subspaces.
- `DigitFiltration.Projective.ProjectionGradings`: Constructs integer gradings from complementary filtration cuts and assembles endomorphisms from their graded blocks.
- `DigitFiltration.Projective.GradedRootOperators`: Develops graded root expansions and special linear filtration orbits alongside projective polynomial scores and multiplicity bounds.
- `DigitFiltration.Projective.SectionSplitting`: Constructs polynomial sections with prescribed node multiplicities and uses their determinant and degree bounds to characterize optimal projective directions.
- `DigitFiltration.Projective.IndexedConvolution`: Constructs projective convolution from normalized divisor evaluations and proves its degree, law, shift, and Frobenius identities.
- `DigitFiltration.Projective.RationalSupportLimits`: Reconstructs rational projective families from triples and transfers support pairing and reduction bounds through finite divisor approximations.
- `DigitFiltration.Projective.StarNormBounds`: Bounds prime-field section norms and reconstructs sharp projective families from three points using midpoint comparisons.
- `DigitFiltration.Projective.LineCoordinates`: Constructs projective line representatives and realizes coordinate scaling and inversion by finitary linear transformations.
- `DigitFiltration.Projective.TernaryJetEstimates`: Bounds the energy of approximate projective pairs and computes codimensions and triangular jet matrices for homogeneous ternary polynomials.
- `DigitFiltration.Projective.PlaneNormLimits`: Extends discrete plane norm inequalities to convolution evaluations and constructs split opposite filtrations from weighted projector decompositions.
- `DigitFiltration.Projective.CoordinateSubspaces`: Defines projective coordinate subspaces and proves induction on finite-dimensional spans by adjoining independent vectors.
- `DigitFiltration.Projective.KernelConvolutions`: Constructs filtrations by adjoining coordinate lines and identifies convolutions of shifted kernel filtrations using incidence and orthogonality.
- `DigitFiltration.Projective.DualKernelLimits`: Builds actions from eventual subgroup actions and uses ultralimits of shifted kernels to obtain projective pairs.
- `DigitFiltration.Projective.OffDiagonalConvolution`: Uses projective triple transitivity and negative pairing bounds to identify off-diagonal convolutions.
- `DigitFiltration.Projective.MixedLineConvolution`: Defines mixed primal-dual lines and identifies crossed convolutions through a common shift formed from the two spans.
- `DigitFiltration.Projective.CommonSlopeWitnesses`: Constructs common slope witnesses from extremal norm bounds and derives mixed line pairing and three-point degree comparisons.
- `DigitFiltration.Projective.FlatConfigurationOrder`: Develops full slope witnesses and turns scaled pairing domination into order relations between compatible flat configurations.
- `DigitFiltration.Profiles.RoundingRepresentation`: Constructs dense projective step families and expresses star evaluations through prime-scale rounding deviations of represented profiles.
- `DigitFiltration.Profiles.RoundingEnergy`: Determines measures from rounding energies, approximates measurable profiles by circle functions, and descends configurations through ranked embeddings.
- `DigitFiltration.Profiles.ExactEnergySplitting`: Bounds centered profile pairings using frame orthogonality and proves exact orthogonal splitting when the projective energy defect vanishes.
- `DigitFiltration.Projective.SplitComponentBounds`: Introduces projective model extensions and bounds energy second differences and pairings with the split component.
- `DigitFiltration.Probability.SampleSpaces`: Defines digit product probability, local uniformity, independence, and transported coordinate blocks alongside invariant split witnesses.
- `DigitFiltration.Probability.FreshBlockSampling`: Constructs independent uniform variables and conditional samplers on fresh digit blocks and aligns uniform realizations by renaming.
- `DigitFiltration.Probability.LeaveOneOutProjection`: Proves barycenter convergence from common leave-one-out projections and constructs disjoint swaps compatible with protected supports.
- `DigitFiltration.Probability.StabilizerGeometry`: Develops convolution cones, uniform barycenters, and fixed-point projections for digit renamings, including projection identities under conditional independence.
- `DigitFiltration.Equivariance.RayEquivalence`: Develops common-ray distances and product geometry for orthogonal convolution cones and relates finite linear basis changes to digit renamings.
- `DigitFiltration.Equivariance.AutomorphismLifts`: Lifts finitary linear automorphisms along ring reductions with prescribed basis images and completes finite independent families to finitary bases.
- `DigitFiltration.Equivariance.PrimePowerActions`: Proves digit carry formulas, constructs finitary renamings over prime-power rings, and derives joint uniformity from independent reduced linear forms.
- `DigitFiltration.Projective.SlicesAndFlats`: Bounds ranks of polynomial preimages through common filtration slices and constructs flat cones from compatible opposite families.
- `DigitFiltration.Projective.PlanePencils`: Derives a projective-plane second-moment inequality from coefficient rank bounds and identifies the norms of pencil and secant line evaluations.
- `DigitFiltration.Projective.ApproximateFunctionals`: Constructs approximate projective functionals from specialized line support and transports them along ranked morphisms.
- `DigitFiltration.Projective.CompatibleModelTowers`: Builds direct limits closed under combinations and adjoints and constructs complete valuation tables with exact split witnesses.
- `DigitFiltration.Projective.SystemDecomposition`: Constructs extensions with exact functionals, invariant elements, and lifted lines to obtain a decomposition of a dominated projective system.
- `DigitFiltration.Profiles.WeightedLines`: Defines weighted digit lines and hyperplanes and characterizes the closed fiber cone orthogonal to unit-weight digit pairs.
- `DigitFiltration.Profiles.FiberFieldExpansion`: Expands projective fiber convolution for bounded measurable digit weights by approximation with disjoint simple weights and introduces flat digit windows.
- `DigitFiltration.Probability.PartitionComplements`: Expresses extended partition filtrations through support complements and proves additivity of block pairings under stabilizer fixedness.
- `DigitFiltration.Replication.IndependentCones`: Proves orthogonality and product convolution identities for independent replication-bounded digit filtrations and constructs their common flat cones.
- `DigitFiltration.Profiles.HyperplaneModels`: Constructs equivariant hyperplane filtrations from finite kernel partitions and transports weighted digit models between embeddings.
- `DigitFiltration.Profiles.SingleDigitSystems`: Constructs single-digit filtration systems over dense prime fibers and realizes weighted lines and hyperplanes on uniform frames.
- `DigitFiltration.Profiles.CombinationCores`: Defines Gram and shear axioms for weighted prime-power digit combinations and constructs dense cores with Gaussian complement moment bounds.
- `DigitFiltration.Replication.RescaledBlocks`: Constructs digit models from disjoint rescaled blocks and proves that normalized replication preserves matrix join ranks.
- `DigitFiltration.Replication.EmbeddingTransport`: Transports supported realizations from the canonical coordinate embedding to arbitrary initial-coordinate embeddings by finitary basis permutations.
- `DigitFiltration.Replication.WeightedBasisPairs`: Extends unit line and hyperplane pairs to weighted basis pairs in fiber cones and proves their common profile relation.
- `DigitFiltration.Profiles.LogarithmicMeasure`: Identifies the single-digit measure with logarithmic measure for primes at least three using an irrational circle translation.
- `DigitFiltration.Profiles.GaussianMomentBounds`: Derives Gaussian even-moment bounds for weighted digit sums and controls shifted stabilizer projections and interval restrictions.
- `DigitFiltration.Profiles.GaussianMomentBoundsPart2`: Derives Gaussian even-moment bounds for weighted digit sums and controls shifted stabilizer projections and interval restrictions.
- `DigitFiltration.Lifts.PrimePowerWindows`: Constructs truncation sums, window filtrations, and their complements for prime-power inputs, with pairing and successor identities.
- `DigitFiltration.Shears.CarrylessComparison`: Constructs digit frame flats and uses truncation shifts to compare prime-power matrix transformations with carryless digit combinations.
- `DigitFiltration.Shears.SignedBasisModels`: Constructs signed basis filtrations, realizes their coefficient pairings, and uses a common mirror renaming for compatible basis changes.
- `DigitFiltration.Shears.ConstantMassInvariance`: Shows that constant-mass basis sums depend only on the spanned subspace and proves the shear identity between even and odd blocks.
- `DigitFiltration.Shears.CompatibilityCalculus`: Characterizes shear compatibility by supports and signed coefficients and proves its preservation under ordinary and projective convolution.
- `DigitFiltration.Shears.MatchedEmbeddings`: Shows that relative embeddings preserve distances, pairings, and projective convolutions on the closure of shear-matched filtrations.
- `DigitFiltration.Lifts.AdaptedResidueBases`: Constructs basis-independent lifts of residue submodules and dual kernels with modularity, equivariance, and shear-matching formulas.
- `DigitFiltration.Lifts.SuccessorRealization`: Splits embedded successor lifts into a base term and weighted residue line and proves closure under squared-integral limits of the weights.
- `DigitFiltration.Lifts.ProjectivePairEstimates`: Identifies lifted projective pairs and proves shift and squared-distance formulas for compatible opposite pairs and independent residue lines.
- `DigitFiltration.Lifts.PlaneWindowEstimates`: Compares lifted plane convolutions with weighted special-fiber models and gives explicit window distance and interpolation bounds.
- `DigitFiltration.Lifts.FiniteComparisonFrames`: Builds finite digit comparison frames and uses complements, swaps, and shears to compare residue sums with carryless sums.
- `DigitFiltration.Lifts.FiniteAssembly`: Bundles prime-power lifts, prepended digits, and bump estimates and proves a prime shear identity for lifted successor filtrations.
- `DigitFiltration.Windows.AnalyticSetup`: Develops flat-window approximation, stabilizer projection estimates, and projective convolutions at integer-labeled nodes.
- `DigitFiltration.Windows.StandardFrames`: Provides standard triples and chart-transformed families for shifted local digit-window constructions.
- `DigitFiltration.Windows.GeometricApproximation`: Approximates supported digit weights by disjoint windows on geometric grids and establishes paired filtration comparisons.
- `DigitFiltration.Windows.PairedComparison`: Develops paired filtration comparisons connecting finite digit models to the synthesis of window towers.
- `DigitFiltration.Windows.TowerMonotonicity`: Proves that containment of flat digit windows induces pointwise order between their filtration towers.
- `DigitFiltration.Windows.OverlapPairings`: Computes pairings of lifted window levels by logarithmic overlap and constructs towers for adjacent splits and truncated subintervals.
- `DigitFiltration.Windows.WeightTowerLimits`: Approximates supported digit weights by generated towers and identifies limit tower pairings through logarithmic weight products.
- `DigitFiltration.Windows.SmallBiasCones`: Constructs orthogonal small-bias cones for uniform residues and bounds flat-window approximation errors by weight self-pairings.
- `DigitFiltration.Fourier.PrimeFieldFibers`: Identifies projective convolution at embedded prime-field points with the corresponding real Fourier kernel.
- `DigitFiltration.Shears.PrimeLocalCoordinates`: Provides a coordinate-shear result for prime-local filtration geometry.
- `DigitFiltration.Assembly.ProfileOrder`: Computes pairings and distances for prime-power assemblies and uses overlaps of profile layers to prove order and shear identities.
- `DigitFiltration.Assembly.FlatDigitBoxes`: Constructs common flat cones for uniform digit families and proves product formulas, entropy distance bounds, and norm bounds for assembled boxes.
- `DigitFiltration.Assembly.TruncationAndStability`: Identifies truncation and shifted projection with profile subtraction and capping and defines Fourier profiles for adapted projective bases.
- `DigitFiltration.Assembly.FractionalSteps`: Computes pairings of fractional projective steps and identifies their real and complex Fourier evaluations with split-profile assemblies.
- `DigitFiltration.Profiles.LogarithmicPairings`: Expresses profile pairings and distances as logarithmic integrals and controls residue mismatch and interlaced envelope errors.
- `DigitFiltration.Assembly.SplitErrorBounds`: Controls digit splitting errors by partition distances, coordinate mismatch probabilities, and squared logarithmic profile differences.
- `DigitFiltration.Assembly.WeightedProfileSums`: Shows that finite weighted profile sums assemble to the corresponding convolution sums of prime-power and special-fiber filtrations.
- `DigitFiltration.Fourier.ShiftEnergy`: Computes log-grid indicator pairings and bounds balanced shift energies and Fourier kernel perturbations for sheared digit filtrations.
- `DigitFiltration.Assembly.AdaptedOverlapPairings`: Decomposes pairs of digit assemblies by layer overlaps and computes exact pairings at distinct adapted projective points.
- `DigitFiltration.Fourier.StepRemoval`: Estimates normalized Fourier step kernels, removes constant contributions from profiles, and identifies shear midpoints by clipped profiles.
- `DigitFiltration.Fourier.PrimePowerShearEdges`: Proves linearity of projective assembly, bounds slopes of shifted Fourier kernels, and lifts shear midpoints using top digits and auxiliary labels.
- `DigitFiltration.Fourier.PartitionedKernels`: Constructs a finite Fourier kernel from a fine measurable digit partition and estimates its slopes and defect by integrated profile gaps.
- `DigitFiltration.Fourier.PiecewiseDecomposition`: Decomposes interlaced profiles into weighted steps and residual profiles and evaluates the Fourier kernel of a shear at infinity.
- `DigitFiltration.Profiles.GapSplitting`: Bounds squared errors for complementary gap fractions and preserves monotonicity when a controlled gap contribution is added to the lower profile.
- `DigitFiltration.Fourier.ShearedFamilyEstimates`: Establishes norm and approximation estimates for the Fourier kernel of a sheared family of digit filtrations.
- `DigitFiltration.Fourier.FiniteApproximation`: Constructs finite Fourier kernels with stabilizer-fixed fibers, controlled projective evaluations, and a pairing bound against complementary supports.
- `DigitFiltration.Fourier.ExactShiftedPairings`: Bounds the projective pairing of a shifted pair-profile convolution in the zero-error case using the excess gap valuation.
- `DigitFiltration.Fourier.PairedComparison`: Packages paired Fourier approximations and bounds sheared profile scores using support pairings and quadratic comparison budgets.
- `DigitFiltration.Fourier.MidpointErrorRestriction`: Identifies the restriction of a node box with error-adjusted midpoint assemblies and combines the support and square-root error terms.

### `Ultraproduct`: Ultralimits and the Gaussianising tower m → m′ → P → Z → A.  (6 modules)
- `Ultraproduct.TightFiltrations`: Constructs ultralimits of tight valued filtrations and proves convergence of joint slope integrals for continuous tests of quadratic growth.
- `Ultraproduct.RankedSystems`: Constructs complete strict ranked ultraproducts, transports componentwise morphisms and actions, and computes associated graded meet ranks.
- `Ultraproduct.BinaryPartitionLifts`: Approximates finite alphabet partitions by binary blocks and bounds scaled local valuations using integrals of shift defects and saturation ranks.
- `Ultraproduct.WeightedGaussianLimits`: Constructs lift-limit Shukta models with tensor independence and proves a bivariate central limit theorem for vanishing-weight sums.
- `Ultraproduct.FolnerReplication`: Uses factorial-divisor Følner weight schemes to construct power-invariant Gaussianizing ultralimits of lifted Shukta models.
- `Ultraproduct.EquivariantExtensions`: Constructs equivariant ranked ultralimits and reindexing extensions and compares reductions with retractions to integral opposite cells.

### `Shukta`: The arithmetic Shukta: definition, existence, Frobenius invariance.  (2 modules)
- `Shukta.AnalyticPrerequisites`: Packages exact local joins, digit-profile criteria, and uniform degree and reduction estimates for arithmetic Shukta analysis.
- `Shukta.RationalExistence`: Constructs rational arithmetic Shukta input with exact local joins, explicit digit intervals, and uniform degree bounds with constant 2000.

### `ShuktaDegree`: Arakelov-type Shukta degrees and the nine uniform estimates (constant 2000).  (21 modules)
- `ShuktaDegree.LatticeDegrees`: Constructs lattice degrees from limits of signed relative ranks and develops reduction, bounded truncation, and degree inequalities for matrix images.
- `ShuktaDegree.DivisorObjectives`: Proves supermodularity and approximation bounds for local-pairing-minus-degree objectives on completed projective families.
- `ShuktaDegree.Elimination.LocalMatrixDefects`: Computes prime-local determinant indices, controls reduction errors by matrix defects, and bounds adelic elimination chains by weighted rank entropy.
- `ShuktaDegree.Elimination.PivotDerivations`: Defines pivot elimination derivations that track adelic matrix defects, dual scores, and weighted rank entropy.
- `ShuktaDegree.Elimination.ProjectionCertificates`: Bounds logarithmic defects under composition and projection and constructs certificates for split maps and appended identity columns.
- `ShuktaDegree.Elimination.CertificateTransfer`: Transfers weighted certificates to generating steps uniformly over auxiliary direct summands and proves finite logarithmic defects for generated subspaces.
- `ShuktaDegree.Elimination.RepeatedMatrixSplits`: Uses repeated split comparisons to bound matrix gains by generating-step entropy and records these gains in the group completion.
- `ShuktaDegree.AdditiveSeparation`: Constructs invariant majorants for weighted generator relations using finite-group averaging and nonpositive weights on the relation kernel.
- `ShuktaDegree.AdelicConstruction`: Constructs a Shukta degree from invariant additive relations and develops adelic subspaces and dyadic grid convolution bounds.
- `ShuktaDegree.Nodes.RationalMatrixBounds`: Bounds rational matrix defects for scaled power rows and graph maps and controls rank gains in integral node reductions.
- `ShuktaDegree.Nodes.LocalEvaluationPairings`: Bounds prime-local node evaluation values and centered filtration pairings by local matrix defects.
- `ShuktaDegree.Nodes.HeightCorrections`: Controls adjusted degree under multiplication by a vanishing form and bounds binary evaluation defects using height and power-row corrections.
- `ShuktaDegree.Nodes.TelescopingBudgets`: Combines integral node degree estimates and prime-local reduction errors into common adelic budgets for sections and fiber steps.
- `ShuktaDegree.Nodes.FiniteJetProfiles`: Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints.
- `ShuktaDegree.Nodes.FiniteJetProfilesPart2`: Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints.
- `ShuktaDegree.Nodes.FiniteJetProfilesPart3`: Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints.
- `ShuktaDegree.Nodes.FiniteJetProfilesPart4`: Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints.
- `ShuktaDegree.Nodes.FiniteJetProfilesPart5`: Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints.
- `ShuktaDegree.Nodes.AbcConfiguration`: Defines the four-node configuration for coprime additive triples and bounds graph pullback degrees using local defects and weighted jet deficits.
- `ShuktaDegree.Nodes.LocalJetTransport`: Tracks shifts and integral changes of basis through localized jet evaluations to bound valuation pairings by graph defects.
- `ShuktaDegree.Nodes.GridMidpointEstimates`: Combines blockwise degree bounds for four-node sections with grid midpoint inequalities and quantitative near-maximizers.

### `NumberFieldTransfer`: Restriction of scalars to Galois number fields; node families and pairings.  (22 modules)
- `NumberFieldTransfer.Scalars.IntegralCoordinates`: Develops restriction-of-scalars matrices, Galois actions, and prime-local scalar extension data using integral bases and residue maps.
- `NumberFieldTransfer.Scalars.StableBlockRanks`: Builds complete relative-rank systems on scalar-stable coordinate blocks and transports their ranks and shifts to coefficient-ring subspaces.
- `NumberFieldTransfer.Scalars.PrimeComponents`: Constructs prime components from idempotent approximations, bounds residue rank and weighted defects, and assembles the Galois field Shukta package.
- `NumberFieldTransfer.Nodes.ConstraintMatrices`: Represents node constraints by truncated integral symmetric-power matrices and bounds their entries at every archimedean embedding.
- `NumberFieldTransfer.Nodes.PullbackDegrees`: Bounds degrees of node step boxes, pullbacks, shifted spans, and saturations using estimates for the houses of node factor coefficients.
- `NumberFieldTransfer.Nodes.ReductionErrors`: Controls degrees and prime-weighted rank losses under node saturation, affine evaluation, and residue reduction.
- `NumberFieldTransfer.Nodes.LevelTransitions`: Constructs integral transition matrices for common node levels and bounds their degree losses and affine evaluation degrees.
- `NumberFieldTransfer.Filtrations.InvariantDecomposition`: Decomposes filtrations into invariant and orthogonal components, constructs fixed atoms, and bounds degrees using finite generated step sets.
- `NumberFieldTransfer.Sampling.TranslatedBoxes`: Controls residue probabilities and entropy errors for shifted integral basis sampling boxes in the short-window triple construction.
- `NumberFieldTransfer.Filtrations.RationalBoxApproximation`: Constructs rational approximations to box sums and partition projections with controlled degree, reduction error, and exceptional prime weight.
- `NumberFieldTransfer.Sampling.BasisResidueDecoding`: Decodes modular basis residue samples and constructs integral grid approximations with controlled supports, degrees, and rounded projective evaluations.
- `NumberFieldTransfer.Filtrations.LocalShearTransfer`: Establishes isometric local embeddings of partition filtrations and transfers projective and pairing bounds through quotient splitting and coordinate shears.
- `NumberFieldTransfer.Nodes.DivisorReduction`: Reduces graded divisors and their filtrations to residue fields and controls local jet pairings through integrated reduction orders.
- `NumberFieldTransfer.Frobenius.RoundedModuli`: Controls rounded prime-power moduli and bounded local filtration lifts and constructs reduced Frobenius divisors with degree bounds.
- `NumberFieldTransfer.Sampling.RandomizedRadixLifts`: Constructs uniform randomized radix splits and kernel lifts with wraparound bounds and controls the resulting Frobenius pairing errors.
- `NumberFieldTransfer.Sampling.ResidueTowerRecursion`: Builds prime-power residue towers and identifies prefix and full probe kernels through mixed-radix coordinates and Frobenius compatibility.
- `NumberFieldTransfer.Sampling.TowerCapacity`: Proves terminal translation invariance and chooses uniformizers and tower moduli satisfying simultaneous capacity, size, and approximation bounds.
- `NumberFieldTransfer.Nodes.SampledShearGraphs`: Constructs sampled integral nodes with discriminant criteria and builds labeled shear edges from arithmetic interval couplings.
- `NumberFieldTransfer.Nodes.RandomTupleMixing`: Controls random node failure and approximation error, proves prime-system mixing, and extends configurations by integral nodes.
- `NumberFieldTransfer.Nodes.FiniteAndInfinitePairings`: Constructs finite and infinity node extensions with global pairing lower bounds and controls infinity Fourier evaluations by swapped profile assemblies.
- `NumberFieldTransfer.Nodes.GaloisAssembly`: Assembles integral Galois node data and obtains convolution norm, projective derivative, and interpolation pairing bounds.
- `NumberFieldTransfer.Nodes.DivisorInterpolation`: Constructs divisor interpolation data and transfers finite and infinite shear evaluation bounds while controlling height, degree, and integrated reduction order.

### `Amplification`: Amplification, split-prime windows, Frobenius/Galois budgets and projective nodes.  (40 modules)
- `Amplification.Theta.QuadraticContraction`: Proves convergence bounds for the theta iteration using an interpolated quadratic fixed profile and establishes the scales needed for interval indicators.
- `Amplification.Windows.InterpolationScales`: Constructs node interpolation bases and partial saturations and specifies the scales and rank integrands for digit approximation.
- `Amplification.Theta.ProfileInterlacing`: Constructs bounded interlaced digit profiles and estimates projective node scores using fixed points and Frobenius factorization.
- `Amplification.Windows.TrimmedWeights`: Establishes prime-window error budgets and modular couplings and controls Fourier kernel errors from trimming digit weights.
- `Amplification.Windows.QuarticTiles`: Establishes grid scale and degree budgets and bounds sums of tile profiles above and below by the quartic smoothing kernel.
- `Amplification.Lifts.CenteredComparisons`: Uses Fano bounds, centered lift geometry, and independent splice configurations to control partition and convolution approximation errors.
- `Amplification.Lifts.ResidueTowerPairings`: Develops residue tower and integral Vandermonde constructions and bounds truncated depth integrals by prime-place valuation pairings.
- `Amplification.Theta.PairedProfileSymmetry`: Combines profile-swap averaging and shear invariance with projection, cancellation, and quantitative error bounds for a theta step.
- `Amplification.Windows.ModulusBootstrap`: Defines the square-root modulus bootstrap and iterated trimming and constructs snapped exponential grids and tiled windows from smoothed tent bumps.
- `Amplification.Lifts.ShiftedStepProfiles`: Builds shifted step-box profiles and controls special-fiber shear pairings and projective approximation using Fano and carry probability bounds.
- `Amplification.Galois.ThetaWitnesses`: Constructs Galois-indexed digit reductions and paired theta witnesses and transfers their estimates to single-coordinate valuation entries.
- `Amplification.Galois.ThetaTableAssembly`: Combines digit profiles and valuation entries by convolution and controlled scaling and obtains theta table entries from the uniform node construction.
- `Amplification.Galois.IndicatorLiftBootstrap`: Builds equivariant indicator and grid lifts from theta entries and advances valuation tables through square-root modulus shear amplification.
- `Amplification.Galois.ThreeNodeBudget`: Provides the degree budget used for the three-node Galois bump construction.
- `Amplification.Galois.ThreeNodeBumps`: Verifies the canonical shear matrices and uses the three-node degree estimate to turn flat-window entries into shifted bump entries.
- `Amplification.Galois.SingleBumpApproximation`: Proves the Shukta approximation bound for a single rescaled smoothed bump and controls its numerical parameters.
- `Amplification.Galois.TiledWindowEntries`: Establishes valuation table estimates for tiled windows and splits single-channel entries into dyadic ramp slices.
- `Amplification.Galois.TiledProfileAssembly`: Combines lower, prime, and remainder table hypotheses into rational tiled profile approximations with controlled reductions and shift invariance.
- `Amplification.Galois.StepTruncationTransfer`: Constructs two-stage shifted step lifts and transfers norm, pairing, and entropy estimates through modular decompositions.
- `Amplification.Galois.ProjectivePairLowerBound`: Transfers a lower bound from total logarithmic valuation to projective pairings with a loss controlled by the approximation error.
- `Amplification.Galois.FiniteProbeComparisons`: Uses finite probes and projective scale bounds to control local point families and transfer prime-weighted convolution errors to global distance bounds.
- `Amplification.Galois.TwistedCarryCoupling`: Constructs uniform twisted carry couplings and transfers their mismatch and quotient-box bounds into local-place pairing estimates.
- `Amplification.Galois.ShearPaths`: Constructs step-box shear paths and uses disjoint replication and equivariant coupling to obtain rational adjusted-degree approximants.
- `Amplification.Frobenius.StageRealizations`: Constructs compatible Frobenius stage realizations at selected primes and bounds pairing contributions from independent side samples.
- `Amplification.Frobenius.ResiduePatching`: Controls residue-splice perturbations and selects tower stage moduli meeting capacity, support, and norm preservation bounds.
- `Amplification.Frobenius.CombinedDigitReductions`: Combines tiled and twisted limit digit reductions and bounds the distances between full, prefix, middle, and replicated evaluations.
- `Amplification.Projective.DerivativeLowerBounds`: Transfers energy and distance estimates to projective pairing and derivative lower bounds with explicit interpolation and entropy errors.
- `Amplification.Projective.IntervalShearData`: Constructs finite node comparison data for integer intervals and expresses digit-gap pairings as logarithmic integrals.
- `Amplification.Projective.NodeEnergyBounds`: Uses a profile parallelogram identity to bound summed node pairings by scaled gap energy and comparison errors.
- `Amplification.Projective.InsertedNodes`: Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights.
- `Amplification.Projective.InsertedNodesPart2`: Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights.
- `Amplification.Projective.InsertedNodesPart3`: Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights.
- `Amplification.Projective.ShearGraphNorms`: Develops norm bounds for the shear graph used in Galois digit filtration comparisons.
- `Amplification.Projective.ShearPerturbation`: Relates projective frames under a negative shear and bounds changes in squared convolution norm under probabilistic coupling.
- `Amplification.Frobenius.AdjustedDegreeAssembly`: Combines replicated prime couplings into adjusted-degree estimates and derives local residue slope bounds for the normalized interpolation divisor.
- `Amplification.Frobenius.ShiftStepBounds`: Constructs Frobenius shift comparison data and controls infinity orders, swapped filtration norms, and place pairings for identity and nontrivial automorphisms.
- `Amplification.Frobenius.CoordinateBlockPairings`: Separates residue fiber indices from independent samples and bounds coordinate profile masses using compatible block pairings.
- `Amplification.Frobenius.ReducedMassBound`: Bounds a coordinate profile mass by the pairing of its reduced realization up to an explicit inverse-power error.
- `Amplification.Frobenius.IndependentShearUpdates`: Proves uniformity under modular shears and bounds the reduced realization's pairing after an independent coordinate update.
- `Amplification.Frobenius.ResidueSpliceBounds`: Aggregates coordinate mass bounds into a residue-splice pairing and controls the reduced pairing error after a nonzero-residue shear.

### `Chebotarev`: Chebotarev-type grid bookkeeping.  (3 modules)
- `Chebotarev.SplitPrimeClusters`: Constructs a Frobenius-invariant arithmetic Shukta and obtains short clusters of split primes with controlled generators and logarithmic mass.
- `Chebotarev.ReplicatedPrimeWeightBounds`: Constructs admissible split-prime residue towers and combines replicated digit witnesses and auxiliary local pairings into a global prime-weighted inequality.
- `Chebotarev.WeightedPrimeGridEstimate`: Deduces the asymptotic weighted Chebotarev prime grid estimate and controls the error from rounding the scale.

### `PrimeEstimate`: The one-sided prime estimate with error O(x^{-δ}) and smoothing.  (5 modules)
- `PrimeEstimate.QuarticSmoothing`: Introduces quartic smoothing, exponential tail transforms, weighted prime grid estimates, and the zero-free half-plane predicate.
- `PrimeEstimate.StepBoxEntropy`: Compares supported entropy integrals with discrete box profiles using shifted quadratic bounds for the theta iterates.
- `PrimeEstimate.TiledWindowSums`: Approximates the quartic kernel by depth Riemann sums and padded counts, and constructs discretized tiled windows with controlled errors.
- `PrimeEstimate.DepthIntegrals`: Bounds quartic kernel increments by truncated depth integrals and controls the small-prime and logarithmic cutoff errors.
- `PrimeEstimate.PrimeIntervalMass`: Bounds the sums of prime logarithms and logarithm-weighted reciprocals over a finite prime interval.

### `ZeroFree`: Landau/Laplace analytic bootstrap: zero-free half-plane Re s > 1/2 for (s−1)ζ_K.  (3 modules)
- `ZeroFree.HalfPlaneTheorem`: Frobenius pairing estimates and telescoping comparisons, assembled into the main zero-free theorem: for every number field K, (s - 1) * dedekindZeta K s has a zero-free holomorphic continuation to Re s > 1/2.
- `ZeroFree.LaplaceContinuation`: Expresses smoothed prime discrepancies through Laplace transforms of weighted prime Dirichlet series and transfers truncated grid estimates to full estimates.
- `ZeroFree.FrobeniusGridCriterion`: Uses exponential discrepancy decay and holomorphic continuation of weighted prime series to deduce Dedekind zeta zero-freeness from Frobenius grid estimates.

### `HeckeArtin`: Hecke characters, theta/Mellin machinery, Artin towers, the Dedekind functional equation and ERH.  (8 modules)
- `HeckeArtin.RayCharacters`: Defines Hecke ray characters, their L-functions and continuation, the Dedekind zeta hypotheses, and Frobenius prime-power Dirichlet data.
- `HeckeArtin.ArtinTowerFactors`: Supplies finite character indexing, prime-ideal transport, and entire inverse completion factors for Artin tower reductions.
- `HeckeArtin.Theta.ArchimedeanSetup`: Defines the parity Gaussians, trace Fourier transform, and unit-averaged theta series used in the Hecke and Dedekind zeta functional equations.
- `HeckeArtin.Theta.AffineGaussianSums`: Proves absolute summability of Gaussians on injective affine images of the integer grid using coordinatewise inverse-square decay.
- `HeckeArtin.Theta.PoissonDuality`: Proves Poisson summation on fractional ideals, unit-averaged theta inversion, and uniform Gaussian tail decay.
- `HeckeArtin.Theta.MellinContinuation`: Computes the Mellin transform of unit-averaged theta series and constructs entire regularized cone series with reflection and growth bounds.
- `HeckeArtin.DedekindFunctionalEquation`: Reindexes ideal-class sums as cone series and uses trace duality to prove the completed Dedekind zeta functional equation.
- `HeckeArtin.ExtendedRiemannHypothesis`: Proves the Extended Riemann Hypothesis for the Dedekind zeta function of every number field.

