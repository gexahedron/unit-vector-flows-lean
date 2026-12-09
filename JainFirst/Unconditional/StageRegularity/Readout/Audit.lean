module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace
public import JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage
public import JainFirst.Unconditional.StageRegularity.Readout.WeightedReadout

/-!
# Audit of package W (weighted readout)

Every public theorem of `Readout/*.lean` depends only on the three standard axioms, and the
package statement `WeightedReadout G φ` of `Interfaces.lean:371` is proved with no hypothesis
beyond the graph data (`example` at the end).
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

set_option autoImplicit false

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageBoundaryBrane_support_uniformlyLocallyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageBoundaryBrane_support_uniformlyLocallyConnected

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreMap_map_mem_boundaryBrane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreMap_map_mem_boundaryBrane

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedReadout_inclusion_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedReadout_inclusion_dist

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialTube_weightedMapBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatialTube_weightedMapBall

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_weightedReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCoreSpatial_weightedReadout

/-- info: 'JainFirst.Unconditional.StageRegularity.weightedReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.weightedReadout

/-- Package W: the statement `WeightedReadout` holds with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : WeightedReadout G φ :=
  weightedReadout G φ

end JainFirst.Unconditional.StageRegularity
