module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Main
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly

/-!
# Audit of package SA (agent `isa`)

One enforced axiom guard per public theorem of `ImageEnd/Sections/` (standard three axioms only), an `example`
showing that the frozen package statement `ImageUniformSections` (`ImageEnd/Interfaces.lean:242`) is proved with no
further hypothesis, and one showing that the image part of the weight cap `ImageEndWeightCap` then follows through the
frozen assembly `imageEndWeightCap_of_sections` with no further hypothesis.
-/

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_sphereProductFrame_commonForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_sphereProductFrame_commonForm

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_chord_of_sets_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_chord_of_sets_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.chordFinalFrameData_tangentEndomorphism_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.chordFinalFrameData_tangentEndomorphism_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.chordFlow_imageSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.chordFlow_imageSeed

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.isClosed_imageFrozenSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.isClosed_imageFrozenSet

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.not_mem_interior_of_mem_closure_endFreeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.not_mem_interior_of_mem_closure_endFreeRegion

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageLower_apply_of_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageLower_apply_of_chord

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEnd_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEnd_transverse

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageLower_not_mem_frozenSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageLower_not_mem_frozenSet

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageFinal_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageFinal_frozen

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageFinal_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageFinal_cover

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageUniformSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageUniformSections

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- Package SA, the frozen statement, with no further hypothesis. -/
example : ImageUniformSections G φ edge hR := imageUniformSections G φ edge hR

/-- The image part of the weight cap, with no further hypothesis (frozen assembly + SA). -/
example : ImageEndWeightCap G φ edge hR :=
  imageEndWeightCap_of_sections G φ edge hR (imageUniformSections G φ edge hR)

end Examples

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
