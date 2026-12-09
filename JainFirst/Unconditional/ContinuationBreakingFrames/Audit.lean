module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
public import JainFirst.Unconditional.ContinuationBreakingFrames.Offset
public import JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.Neck
public import JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet
public import JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames
public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation
public import JainFirst.Unconditional.ContinuationBreakingFrames.EndJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Branes
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
public import JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.ContinuationBreakingFrames.Admissible
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-! # Axiom checks for the lane `continuation_breaking_frames`

Blueprint action `continuation-maps--breaking-uniform-frames`: the final theorem is
`paperBreakingFrames` (Paper.lean), with the retained choice `retainedPaperFrames`. Every
public declaration registered by the modules `Interfaces`, `Restored`, `UniformTube`, `Offset`, `RotationFrame`, `Neck`, `NeckJet`, `SpliceFrames`, `BreakingSplice`, `UniformSections`, `Assembly`, `FlowRotation`, `EndJets`, `Branes`, `ClassGeneric`, `ClassEnds`, `PaperCompact`, `MovingFlow`, `MovingFrame`, `MovingSplice`, `MovingSections`, `MovingAssembly`, `Admissible`, `MovingJets`, `MovingPaper` and `Paper` of
`JainFirst.Unconditional.ContinuationBreakingFrames` depends at most on `propext`,
`Classical.choice` and `Quot.sound`. Each guard records the exact message. Compiler-generated
equation and matcher declarations (`eq_`, `match_`) and private or internal declarations are
not listed; the exhaustive scan in `AuditScan` covers every constant of these modules. -/

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.frames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily.start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFramesOf.toPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFramesOf.toPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.backgroundSet_subset

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.domain

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.domain_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.domain_open

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet_actual

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet_frameNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.featureSet_frameNorm

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.frameFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.frameFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.frameNormBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.frameNormBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.jetBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.jetBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.principal

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.principal_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.principal_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.radius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.radius_pos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout_injective

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout_injective_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout_injective_ball

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.readout_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.zeroth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.zeroth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.zeroth_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.zeroth_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.centre_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.centre_map

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.core_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.core_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.full_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.full_ends

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.full_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.full_sides

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.lower_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.lower_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.lower_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.lower_support

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.lower_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.lower_tangent

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.offset

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.offset_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.offset_ae

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.physical_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.physical_residual

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.planes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.principal_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.principal_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.readout_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.readout_tube

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.section_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.section_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.tube

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.tube_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.tube_radius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.upper_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.upper_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.upper_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.upper_support

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.upper_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.upper_tangent

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.zeroth_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.zeroth_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mono_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.mono_start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.preglue_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.preglue_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.toBreakingFrameFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.toBreakingFrameFamily

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PaperBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PaperBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PaperBreakingFrames.toPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PaperBreakingFrames.toPreglue

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mono_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.mono_start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.preglue_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.preglue_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.toBreakingFrameFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.toBreakingFrameFamily

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.compactFramesJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.compactFramesJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureDerivativeNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureDerivativeNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesFeatureNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesJetNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesJetNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesTraceAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesTraceAtlas

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesTraceManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFramesTraceManifold

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Restored` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.background_mem_domain

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.features_deriv_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.hasFDerivAt_sectionMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.hasFDerivAt_sectionMap_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_zero_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_zero_ae

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.core_of_native_of_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.core_of_native_of_readout

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.framedSectionAt_of_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.framedSectionAt_of_restored

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.hasFDerivAt_restoredSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.hasFDerivAt_restoredSection_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_1

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.mem_boundedCompositionDomain_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.mem_boundedCompositionDomain_of_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.offset_ae_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.offset_ae_residual

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection_physical

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.restoredSection_zero

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ActualFrameFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ActualFrameFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_feature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_feature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.coe_compAmbientEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.coe_compAmbientEmbedding

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.compAmbientEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.compAmbientEmbedding

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformBall_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformBall_of_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformCoefficientDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformCoefficientDomain

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformCompactNativeTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformCompactNativeTube

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Offset` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_offset_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_offset_of_window

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_2

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.offset_vanish_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.offset_vanish_of_window

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ambientFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ambientFrame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ambientFrame_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ambientFrame_matrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ambient_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ambient_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.matrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.matrixMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.matrixMap

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.matrixMap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.matrixMap_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.norm_fderivWithin_ambientFrame_matrix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.norm_fderivWithin_ambientFrame_matrix_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ofStripProductTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ofStripProductTransport

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.orthogonal

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.readMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.readMap

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.readMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.readMap_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.rotation_base_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.rotation_base_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.rotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.rotations

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.tangentFromModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.tangentFromModel

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.tangentFromModel_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.tangentFromModel_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.transport

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Neck` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.chordChart_small_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.chordChart_small_nhds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negativeWindow_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negativeWindow_small

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positiveWindow_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positiveWindow_small

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_atBot_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_atBot_small

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_atTop_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_atTop_small

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_closedBall_subset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_closedBall_subset_target

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_finite_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_finite_between

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_compactImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_compactImage

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_compactImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_compactImage

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_windowImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_windowImage

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_cutoff_combination_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_cutoff_combination_lt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.windowImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.windowImage

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.chartSpliceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.chartSpliceMap

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.contDiffOn_straight_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.contDiffOn_straight_ambient

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negativeBand_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negativeBand_small

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positiveBand_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positiveBand_small

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_chartSpliceMap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_chartSpliceMap_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_straight_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_straight_fderiv_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_straight_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_straight_fderiv_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_chartSplice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_chartSplice_le

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NeckSplice.smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.rot

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationFamily.smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.backShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.backShift

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.backShift_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.backShift_neck

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.continuous_backShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.continuous_backShift

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_fderiv_bound_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_fderiv_bound_of_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_splicedRotationField_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_splicedRotationField_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.le_lengthShift_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.le_lengthShift_of_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.leftAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.leftAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.leftAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.leftAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.lengthShift_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.lengthShift_add

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.lengthShift_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.lengthShift_le_of_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.lengthShift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.lengthShift_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData.congr_simp

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData_R' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData_R

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData_U

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckSpliceData_close

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckTransport

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.neckTransport.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.neckTransport.congr_simp

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_pi_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_pi_le'

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rightAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rightAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rightAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rightAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.spliceFixed_of_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.spliceFixed_of_ends

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedConst

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedConst.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedConst.congr_simp

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedConst_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedConst_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedMatrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedMatrix_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedMatrix_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedMatrix_strip

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField_matrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField_matrix_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField_matrix_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField_matrix_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.splicedRotationField_matrix_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.stripMap_neck_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.stripMap_neck_coordinate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.stripSphereCoordinate_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.stripSphereCoordinate_apply_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.unitOrtho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.unitOrtho

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.unitOrtho_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.unitOrtho_spec

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.back_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.back_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.exists_straight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.exists_straight_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.exists_unstraight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.exists_unstraight_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.flow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.flow_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.incl_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.incl_straight

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.incl_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.incl_strip

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.raw_straightC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.raw_straightC

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.toRotationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.toRotationFamily

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.transpose_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.ChordRotationFlow.transpose_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tu

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tu_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tu_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tw_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.Tw_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.field_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.frameBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.frameBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.leftAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.leftAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.leftAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.leftAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mapBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mapBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.map_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.rightAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.rightAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.rightAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.rightAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.start_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeSplicedFrames.start_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tu

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tu_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tu_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tw_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.Tw_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.field_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.frameBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.frameBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.leftAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.leftAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.leftAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.leftAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mapBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mapBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.map_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.rightAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.rightAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.rightAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.rightAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.start_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveSplicedFrames.start_at

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_rotateAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_rotateAmbient

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negative_neck_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negative_neck_close

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positive_neck_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positive_neck_close

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_rotateAmbient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_rotateAmbient_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.mulVecBil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.mulVecBil

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.mulVecBil_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.mulVecBil_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeSplicedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeSplicedFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveSplicedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveSplicedFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_raw_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_straightC_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_straightC_raw_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_straight_raw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_straight_raw_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_rawProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_rawProj_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_sphereIncl_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_sphereIncl_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rawProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rawProj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rawProjBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rawProjBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rawProjBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rawProjBound_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rawProj_sphereIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rawProj_sphereIncl

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.raw_straightC_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.raw_straightC_coordinate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.raw_straightC_coordinate_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.raw_straightC_coordinate_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotateAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotateAmbient

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereIncl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereIncl_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereIncl_eq_rotateAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereIncl_eq_rotateAmbient

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.straightC_coordinate_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.straightC_coordinate_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.transposeCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.transposeCLM

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.transposeCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.transposeCLM_apply

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.compactTube_lower_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.compactTube_lower_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.compactTube_upper_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.compactTube_upper_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_jetBackground_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_jetBackground_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformFramedSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformFramedSections

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_3

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_stripMap_prodMk_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_stripMap_prodMk_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.uniformSectionsDerivFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.uniformSectionsDerivFinite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.uniformSectionsDerivProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.uniformSectionsDerivProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.uniformSectionsJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.uniformSectionsJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.uniqueDiffOn_closedStrip_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.uniqueDiffOn_closedStrip_sections

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Assembly` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.ambientFrame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.ambientFrame_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.clock

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.clock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.clock_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.featureSet_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.featureSet_rotation

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.features_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.flow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.frameFeature_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.frameFeature_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.preglue_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.preglue_mid

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.readout_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.readout_centre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.spliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.spliced

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.spliced_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.spliced_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.spliced_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.spliced_start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.toNegativeBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.toNegativeBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.ambientFrame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.ambientFrame_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.clock

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.clock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.clock_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.featureSet_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.featureSet_rotation

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.features_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.flow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.frameFeature_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.frameFeature_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.preglue_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.preglue_mid

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.readout_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.readout_centre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.spliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.spliced

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.spliced_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.spliced_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.spliced_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.spliced_start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.toPositiveBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.toPositiveBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_rotationFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_rotationFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.assemblyJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.assemblyJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₀

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₀_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₀_subset

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₁

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₁_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.boundaryCompact₁_subset

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.chartSymm_lowerPlane_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.chartSymm_lowerPlane_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.chartSymm_upperPlane_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.chartSymm_upperPlane_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.continuous_rotPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.continuous_rotPos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.continuous_rotationFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.continuous_rotationFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_boundaryCompacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_boundaryCompacts

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_boundaryCompacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_boundaryCompacts

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.feature_mem_rotationFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.feature_mem_rotationFeatures

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.image_sphereIncl_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.image_sphereIncl_subset

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_boundaryCompact₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_boundaryCompact₀

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_boundaryCompact₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_boundaryCompact₁

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_rotationFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_rotationFamilies

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_rotationFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_rotationFeatures

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeCompactFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeCompactFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveCompactFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveCompactFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_rotationFeature_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_rotationFeature_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotPos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotTangent

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotTangent_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotTangent_ambient

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotTangent_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotTangent_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotationFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotationFamilies

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotationFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotationFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.rotationFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.rotationFeatures

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereIncl_productRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereIncl_productRotation

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.toRotations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.toRotations

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.chordRotationFlowOfHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.chordRotationFlowOfHeight

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.chordRotationFlowOfZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.chordRotationFlowOfZero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_exp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_exp_smul

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_sphereHeightRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_sphereHeightRotation

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.hamiltonianFlow_eq_chordFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.hamiltonianFlow_eq_chordFlow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.heightRotationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.heightRotationFamily

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.EndJets` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_chordReadout_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_chordReadout_fderiv_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_firstJet_bound_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_firstJet_bound_of_witnesses

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_tail_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_tail_fderiv_bound

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Branes` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.CompactBreakingFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.CompactBreakingFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.CompactBreakingFramesOf.toFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.CompactBreakingFramesOf.toFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.branesJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.branesJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeCompactFrames_branes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeCompactFrames_branes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeCompactFrames_ofSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeCompactFrames_ofSets

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveCompactFrames_branes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveCompactFrames_branes

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveCompactFrames_ofSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveCompactFrames_ofSets

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high_boundaryless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high_boundaryless

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high_manifold

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.high_support

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low_boundaryless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low_boundaryless

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low_manifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low_manifold

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.low_support

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.nondegenerate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NondegenerateEnd.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.classGenericJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.classGenericJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.compactFamilyBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.compactFamilyBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.contMDiff_cobordismFixedBoundary_sphereProductInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.contMDiff_cobordismFixedBoundary_sphereProductInclusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_endChords_of_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_endChords_of_levels

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_endpointStrip_firstJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_endpointStrip_firstJet_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_finalFrameWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_finalFrameWitness

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_firstJet_bound_of_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_firstJet_bound_of_nondegenerate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_kStrip_firstJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_kStrip_firstJet_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nondegeneratePair_chordFlow_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nondegeneratePair_chordFlow_of_zero

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.cylNondegenerateEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.cylNondegenerateEnd

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.finalNondegenerateEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.finalNondegenerateEnd

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_finalRotationFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_finalRotationFlow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_heightRotationFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_heightRotationFlow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_stageRotationFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_stageRotationFlow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.stageNondegenerateEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.stageNondegenerateEnd

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.stage_nondegeneratePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.stage_nondegeneratePair

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PaperContinuationCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PaperContinuationCompact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_compactFinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_compactFinal

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_compactPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_compactPhysical

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_incomingToOrdinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_incomingToOrdinary

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_of_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_of_moving

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_ordinary

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_ordinaryToIncoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_ordinaryToIncoming

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_ordinaryToSelectedIncoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_ordinaryToSelectedIncoming

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_selectedCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_selectedCompact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_selectedIncomingToOrdinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_selectedIncomingToOrdinary

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.continuous_sphereCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.continuous_sphereCoords

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negative_neck_close'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_negative_neck_close'

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positive_neck_close'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.eventually_positive_neck_close'

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.fullIncl_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.fullIncl_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.negative_neckSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.negative_neckSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_raw_sphereCoordsC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_raw_sphereCoordsC_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_sphereProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_sphereProj_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.positive_neckSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.positive_neckSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.raw_sphereCoordsC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.raw_sphereCoordsC_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.raw_sphereCoordsC_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.raw_sphereCoordsC_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.raw_stripMap_sphereCoordsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.raw_stripMap_sphereCoordsC

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoords

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC_apply

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC_coordinate_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC_coordinate_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereInclusion_apply'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereInclusion_apply'

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereProj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereProjBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereProjBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereProjBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereProjBound_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereProj_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereProj_incl

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_back_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_back_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_flow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_flow_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_straightC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_straightC_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_straight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.zeroCoordinates_straight_eq

/-- info: 'TauCeti.SmoothEmbedding.id.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.SmoothEmbedding.id.congr_simp

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_complex

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_movingFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_movingFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_movingFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_movingFeatures

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_prod

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.actualFrameFeature_single

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_movingAssemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.contDiff_movingAssemble

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.continuous_movingFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.continuous_movingFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.continuous_movingPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.continuous_movingPos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_movingAmbientFrame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_movingAmbientFrame_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_movingFeatures_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_movingFeatures_norm_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.frameOfActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.frameOfActual

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.frameOfActual_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.frameOfActual_matrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.incl_eq_movingPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.incl_eq_movingPos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_movingFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_movingFeatures

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAmbientFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAmbientFrame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAmbientFrame_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAmbientFrame_matrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemble

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemble_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemble_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFeature

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFeature_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFeature_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFeatures

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFrameBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFrameBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingFrameBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingFrameBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingMatrix

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPos

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_neckRotationFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_neckRotationFields

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_neckRotationFields_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_neckRotationFields_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_negativeMovingRotationFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_negativeMovingRotationFields

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_negativeMovingRotationFields_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_negativeMovingRotationFields_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_moving_map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_negative_moving_map_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_positiveMovingRotationFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_positiveMovingRotationFields

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_positiveMovingRotationFields_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_positiveMovingRotationFields_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_moving_map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_positive_moving_map_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.idRotationFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.idRotationFamily

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoords_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoords_close

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.straight_bound_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.straight_bound_of_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.stripMap_bound_of_straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.stripMap_bound_of_straight

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingSections` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformMovingSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_uniformMovingSections

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_4

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsDerivFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsDerivFinite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsDerivProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsDerivProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsFeatureDerivativeNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsFeatureDerivativeNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsFeatureNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsFeatureNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsJetNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsJetNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingSectionsJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.vertical_continuationPhysicalReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.vertical_continuationPhysicalReadout

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tu

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tu_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tu_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tw_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.Tw_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.ambientBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.ambientBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.ambient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.ambient_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.baseReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.baseReadout

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.baseReadout_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.baseReadout_centre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.baseReadout_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.baseReadout_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.clock

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.clock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.clock_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.features_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.field_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frameBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frameBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frameFeature_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frameFeature_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.leftAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.leftAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.leftAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.leftAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mapBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mapBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.map_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.preglue_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.preglue_mid

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.readout_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.readout_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.rightAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.rightAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.rightAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.rightAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.toNegativeBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.NegativeMovingFrames.toNegativeBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tu

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tu_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tu_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tw_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.Tw_certified

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.ambientBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.ambientBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.ambient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.ambient_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.baseReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.baseReadout

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.baseReadout_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.baseReadout_centre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.baseReadout_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.baseReadout_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.clock

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.clock_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.clock_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.features_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.field_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frameBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frameBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frameFeature_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frameFeature_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.leftAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.leftAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.leftAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.leftAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mapBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mapBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.map_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.preglue_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.preglue_mid

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.readout_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.readout_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.rightAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.rightAlign

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.rightAlign_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.rightAlign_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.toPositiveBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PositiveMovingFrames.toPositiveBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ofEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ofEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ofEq_matrixMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RotationField.ofEq_matrixMap

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_pullback_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_pullback_fderiv_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_pullbackImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.isCompact_pullbackImage

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureDerivativeNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureDerivativeNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyFeatureNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingAssemblyJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeMovingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_negativeMovingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveMovingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.nonempty_positiveMovingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_comp_smooth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.norm_fderivWithin_comp_smooth_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.pullbackImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.pullbackImage

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.pullback_mem_pullbackImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.pullback_mem_pullbackImage

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.sphereCoordsC_pullback

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Admissible` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.MovingBreakingFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.MovingBreakingFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.MovingBreakingFramesOf.toFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.MovingBreakingFramesOf.toFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PaperAdmissibleFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PaperAdmissibleFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.PaperAdmissibleFrames.toFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.PaperAdmissibleFrames.toFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.admissibleBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.admissibleBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.admissibleBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.admissibleBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.admissibleFeatureDerivativeNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.admissibleFeatureDerivativeNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.admissibleFeatureNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.admissibleFeatureNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.admissibleJetNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.admissibleJetNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.admissibleJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.admissibleJetProper

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingJets` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_continuation_fderiv_bound_zeroH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_continuation_fderiv_bound_zeroH

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.exists_endChords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.exists_endChords

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_5

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureDerivativeNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureDerivativeNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperFeatureNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperJetNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperJetNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperTraceAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperTraceAtlas

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperTraceManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.movingPaperTraceManifold

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames_moving

/-! ### `JainFirst.Unconditional.ContinuationBreakingFrames.Paper` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_ambientFrame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_ambientFrame_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_centre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_core_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_core_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_lower_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_lower_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_upper_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.negative_upper_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_ambientFrame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_ambientFrame_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_centre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_core_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_core_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_lower_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_lower_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_upper_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.positive_upper_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.toFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.toFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.toPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames.toPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_ambient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_ambient_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_core_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_core_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_lower_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_lower_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_upper_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.negative_upper_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_ambient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_ambient_bound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_core_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_core_of_native

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_features_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_features_frame

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_frame_beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_frame_beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_frame_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_frame_central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_lower_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_lower_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_upper_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.positive_upper_fibre

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.toFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.toFramesOf

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.toPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames.toPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames.toAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames.toAdmissible

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames.toFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames.toFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_6

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperAdmissibleFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperBreakingFrames_toPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperBreakingFrames_toPreglue

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperCompactJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperCompactJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingBaseNormedGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingBaseNormedGroup

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingBaseNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingBaseNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingFeatureDerivativeNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingFeatureDerivativeNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingFeatureNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingFeatureNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingJetNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingJetNormedSpace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingJetProper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.paperMovingJetProper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.retainedCompactBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.retainedCompactBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.retainedCompactBreakingFrames_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.retainedCompactBreakingFrames_proof_irrel

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.retainedMovingBreakingFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.retainedMovingBreakingFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.retainedMovingBreakingFrames_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.retainedMovingBreakingFrames_proof_irrel

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.retainedPaperFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.retainedPaperFrames

/-- info: 'JainFirst.Unconditional.ContinuationBreakingFrames.retainedPaperFrames_toPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingFrames.retainedPaperFrames_toPreglue
