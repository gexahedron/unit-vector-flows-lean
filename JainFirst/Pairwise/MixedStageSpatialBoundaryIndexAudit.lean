module

public import JainFirst.Pairwise.MixedStageSpatialBoundaryIndex

/-! Kernel dependency checks for the actual mixed-stage boundary index. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStage_uniform_spatialBoundaryIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStage_uniform_spatialBoundaryIndex

/-- info: 'JainFirst.Pairwise.MixedStageBoundaryIndexRealization.compactifiedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.MixedStageBoundaryIndexRealization.compactifiedFrames

/-- info: 'JainFirst.Pairwise.exists_mixedStage_uniform_actualSectionBoundaryIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStage_uniform_actualSectionBoundaryIndex
