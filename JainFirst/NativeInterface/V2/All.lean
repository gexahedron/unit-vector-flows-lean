module

public import JainFirst.NativeInterface.V2.ComponentLabels
public import JainFirst.NativeInterface.V2.Milestones
public import JainFirst.NativeInterface.V2.NormalizedRepresentativeGeometry
public import JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
public import JainFirst.NativeInterface.V2.SubsetContraction
public import JainFirst.NativeInterface.V2.TriangleGauge
public import JainFirst.NativeInterface.V2.TrianglePlumbing
public import JainFirst.NativeInterface.V2.TriangleRecovery

public import JainFirst.NativeInterface.V2.TwoEdgeCornerChart
/-!
# Repaired native analytic interface (V2)

This entry point does not alter V1 or its consumers. Acceptance declarations are open
Props, not existence proofs. `Audit` distinguishes proved lemmas from those targets.

Complete V1 replacement map:
* Data: `Geometry`, `PairData`, `Domain`, `Perturbation`, `Polygon`, `Strip`, `Chord`,
  `PolygonModuli`, `StripModuli`,
  `MatchesEnds`, `ZeroBoundaryForm`, `perturbedDerivative`, `polygonEnergy`,
  `SmoothDomainDependence`, `oneForm`, `PerturbedCR`, `BoundaryStructures`,
  `polygon_solves`,
  `matchesEnds_iff`: unchanged, re-exported through the imported V1 modules.
* Ends: `HamiltonianFlow`, `NondegeneratePair`, `nondegeneratePair_zero`: V2.Ends.
  `ExponentialChordAsymptotics`: unchanged, re-exported. `ChordDecayAcceptance`:
  V2.Sobolev. The defective V1 flow and free endpoint-plane predicates are superseded.
* Sobolev: `EndW1p`, `PolygonLp`, `endNorm`, `AdmissibleExponent`, `AdmissibleWeight`,
  `SobolevData`,
  `SobolevData.measure`, `SobolevData.Valid`, `CylindricalOnEnds`, `weightedJet`,
  `polygonCore`, `PolygonW1p`, `polygonNorm`, `polygonNorm_eq`: unchanged, re-exported;
  the inherited `CompleteSpace` instance for `PolygonW1p` is unchanged, re-exported;
  milestones additionally require V2 realization, traces and uniform frame comparisons.
* Analysis: `FredholmIndexAcceptance`: V2 `PolygonIndexRealization`,
  `StripIndexRealization`, `StationaryOperatorRegularity` and actual decorated indices.
  `NativeChartCoverageAcceptance`, `NativeRegularityAcceptance`: V2.Analysis, conjoined
  with `PolygonChart.Realized` or `StripChart.Realized` in every native acceptance.
  `SingleEvaluationAcceptance`: V2.DiscEndpoints `DiscEndpointAcceptance`.
  `CoherentRegularityAcceptance`: V2.Coherence. `NativeConfigurations`,
  `UniformRightInverseAcceptance`, `QuadraticEstimateAcceptance`,
  `PreglueErrorAcceptance`, `fredholmIndex_of_capping`, `AllIndexRegularityAcceptance`,
  `allIndexRegularity_of_universal`: unchanged, re-exported as chart-level tools only.
* Coherence: `SewingParameters`, `SewingPatch`, `SewingPositive`, `SewingNodal`,
  `sewingPullback`, `SewingCompatible`: unchanged, re-exported. `Coherent`,
  `CoherentDataAcceptance`, `Coherent.matchesEnds`: V2.Coherence. Empty V1 sewing
  acceptance is superseded by realized tree coverage, domain charts and overlaps.
* Boundary: `CodimensionOneFaces`, `ConstantStripBubble`: unchanged, re-exported.
  `StableExtractionAcceptance`, `GromovTopologyAcceptance`,
  `BoundaryExhaustionAcceptance`, `CompactificationAcceptance`,
  `bubbleInclusive_of_compactification`: V2.Boundary, with fixed full convergence.
  `EnergyIndexBoundAcceptance`, `EndGluingAcceptance`: unchanged, re-exported as helpers.
  Milestones require the stronger V2.Gluing `NativeEndGluingAcceptance`.
  `ConstantStripBubbleGluingAcceptance`: superseded by the actual two endpoint-fibre
  realization and that same native gluing condition in the vertex-block milestone.
* Weights: `RelativeClass`, `twistedWeight`, `twistedWeight_add`,
  `twistedWeight_of_class_sum`, `twistedWeight_disc`: unchanged, re-exported. Actual
  smoothing, gauge, potential and zero-summand obligations are in V2.Weights and
  `ApplicationAcceptance`; the coefficient field is exactly characteristic two.

New milestones: `VertexBlockStripSliceAcceptance`, `MarkedPolygonUnitSliceAcceptance`,
`AnnulusSliceAcceptance`. Their arguments include no freely chosen analytic spaces,
CR sections or convergence relations. Empty native fibres can legitimately occur,
so unconditional rejection of an empty analytic atlas would be false. The rejection
lemmas in Ends, Sobolev, Analysis, Coherence, Boundary, FamilyAnalysis and Decorated
cover the precise degeneracies for which a counterexample can be stated.
-/
