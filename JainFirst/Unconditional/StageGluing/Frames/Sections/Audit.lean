module

public import JainFirst.Unconditional.StageGluing.Frames.Sections.Main

/-!
# Audit of package N0c (`UniformFramedCoefficientSections`)

Every public theorem of `Frames/Sections/` uses only the standard axioms (enforced by
`#guard_msgs`), the frozen statement `UniformFramedCoefficientSections` of
`Nonlinear/Interfaces.lean` is proved with no further hypothesis, and with it the open frame action
`FramedRestoredPreglueExists` follows from the remaining package `UniformPreglueJets` alone.
-/

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.roundProduct_fiberChart_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms roundProduct_fiberChart_of_bounds

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.isCompact_frameFeatureClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_frameFeatureClass

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.exists_uniformFrameConstants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniformFrameConstants

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.jetAt_mem_frameClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetAt_mem_frameClass

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.featureMap_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms featureMap_clamp

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.clamp_mem_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clamp_mem_closedStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.featureMap_mem_frameFeatureClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms featureMap_mem_frameFeatureClass

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.coreCompactTube_fiberChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coreCompactTube_fiberChart

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.exists_spatialStripTube_of_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_spatialStripTube_of_radius

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.exists_framedBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_framedBackground

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.exists_framedCoefficientSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_framedCoefficientSection

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.exists_offset_of_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_offset_of_physical

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.exists_uniformFramedRestoredPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_uniformFramedRestoredPreglue

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.uniformFramedCoefficientSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformFramedCoefficientSections

/-- The frozen package statement, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    JainFirst.Unconditional.StageGluing.Nonlinear.UniformFramedCoefficientSections G φ :=
  uniformFramedCoefficientSections G φ

/-- With N0c proved, the open frame action follows from the jet package alone. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hJets : JainFirst.Unconditional.StageGluing.Nonlinear.UniformPreglueJets G φ) :
    JainFirst.Unconditional.StageGluing.Nonlinear.FramedRestoredPreglueExists G φ :=
  JainFirst.Unconditional.StageGluing.Nonlinear.framedRestoredPreglueExists_of_packages G φ hJets
    (uniformFramedCoefficientSections G φ)

end JainFirst.Unconditional.StageGluing.Frames.Sections
