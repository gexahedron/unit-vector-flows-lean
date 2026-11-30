module

public import JainFirst.Native.StripAnalysis.StripRealProductGauge
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanPlateauIndex
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryRealFrames
public import JainFirst.Native.StripAnalysis.StripOrientedPairing
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryData
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryIndex
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedBrane
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordSign
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryOrientation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialChordDeterminants
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryParity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndexParity
public import JainFirst.Floer.V4.PairExistence.RoundGraphGeometricGradedCoherentData

/-! Axiom checks for the actual weighted strip index, geometric chord parity, and same-pair coherent geometry. -/

/-- info: 'JainFirst.Native.StripAnalysis.stripRealProduct_map_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripRealProduct_map_of_orthogonal

/-- info: 'JainFirst.Native.StripAnalysis.disjoint_realImage_of_disjoint_stripProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.disjoint_realImage_of_disjoint_stripProduct

/-- info: 'JainFirst.Native.StripAnalysis.stripEuclideanProductEquiv_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripEuclideanProductEquiv_intertwines

/-- info: 'JainFirst.Native.StripAnalysis.stripEuclideanProductEquiv_map_realImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripEuclideanProductEquiv_map_realImage

/-- info: 'JainFirst.Native.StripAnalysis.index_stripUnitaryPair_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.index_stripUnitaryPair_of_plateau

/-- info: 'JainFirst.Native.StripAnalysis.exists_index_stripEuclidean_of_boundaryPlateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_index_stripEuclidean_of_boundaryPlateau

/-- info: 'JainFirst.Native.StripAnalysis.exists_index_stripEuclidean_of_movingBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_index_stripEuclidean_of_movingBoundary

/-- info: 'JainFirst.Native.StripAnalysis.stripMatrixRealFrame_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripMatrixRealFrame_range

/-- info: 'JainFirst.Native.StripAnalysis.exists_compactified_stripUnitaryRealFrame_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_compactified_stripUnitaryRealFrame_of_gauge

/-- info: 'JainFirst.Native.StripAnalysis.stripMatrixRealFrame_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripMatrixRealFrame_single

/-- info: 'JainFirst.Native.StripAnalysis.exists_pos_mul_det_symplecticBoundaryPairingMatrix_of_orientedBases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_pos_mul_det_symplecticBoundaryPairingMatrix_of_orientedBases

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialBoundaryData_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialBoundaryData_euclidean

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialBoundaryIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialBoundaryIndex

/-- info: 'JainFirst.Floer.V4.roundGraphUntwistedBraneEmbedding_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphUntwistedBraneEmbedding_lagrangian

/-- info: 'JainFirst.Floer.V4.roundGraphUntwistedBraneEmbedding_edge_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphUntwistedBraneEmbedding_edge_mem_range

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialPlanes_map_tangentFromModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialPlanes_map_tangentFromModel

/-- info: 'JainFirst.Floer.V4.graphBraneChordPositiveBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBraneChordPositiveBasis

/-- info: 'JainFirst.Floer.V4.roundGraphHeightChordIntersectionDeterminant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightChordIntersectionDeterminant

/-- info: 'JainFirst.Floer.V4.roundGraphHeightChordGeometricDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightChordGeometricDegree

/-- info: 'JainFirst.Floer.V4.roundGraphRelativeChordGeometricDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphRelativeChordGeometricDegree

/-- info: 'JainFirst.Floer.V4.roundGraphHeightChordIntersectionDeterminant_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphHeightChordIntersectionDeterminant_ne_zero

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatial_boundaryFrameChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatial_boundaryFrameChange

/-- info: 'JainFirst.Floer.V4.roundGraphSpatial_endDeterminant_mul_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatial_endDeterminant_mul_pos_iff

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialBoundaryParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialBoundaryParity

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialIndexParityAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialIndexParityAcceptance

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelative_geometricGradedCoherentData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelative_geometricGradedCoherentData
