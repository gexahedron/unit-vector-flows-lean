module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Bridge

/-!
# Audit of package O4 (`Onto/Bridge.lean`, `Onto/BridgeSupport.lean`)

One enforced axiom guard per public theorem of `Onto/BridgeSupport.lean` and `Onto/Bridge.lean`, and the frozen
interface statement `SpatialChartIndependenceH` (`Interfaces.lean`) proved with no further hypothesis.
-/

@[expose] public section

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.BridgeAudit

open JainFirst.Unconditional.StageGluing.BaseCorrection

/-- The frozen acceptance statement of package O4, with no hypothesis. -/
example : SpatialChartIndependenceH := Onto.spatialChartIndependenceH

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.surjective_of_actualStripStateRegular_of_realTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.surjective_of_actualStripStateRegular_of_realTube

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.spatialChartIndependenceH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.spatialChartIndependenceH

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.injective_mfderiv_of_isometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.injective_mfderiv_of_isometric

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.smoothLeftInverse_apply_of_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.smoothLeftInverse_apply_of_exists

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.norm_vertical_le_of_frame_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.norm_vertical_le_of_frame_identity

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.brane_tangentAt_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.brane_tangentAt_of_eq

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.exists_vertical_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.exists_vertical_gauge

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.BridgeAudit
