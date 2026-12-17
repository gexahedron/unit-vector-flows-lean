module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Sections.Main
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.JointCentres
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Main
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Image

/-!
# Residual regularity of the outgoing-image ends: closing theorems

Coordinator module (5 Dec 2026) joining the four proved packages SA (`imageUniformSections`), JC
(`imageJointCentres`), RR (`imageFinalResidual`) and FT (`imageFrameTransport`) with the checked assembly.

* `imageEndResidualRegularity : ImageEndResidualRegularity G φ edge hR` — at the manuscript boundary structures,
  for every height with the image-end hypotheses, every collar of the chord starts, every end family over it whose
  members at the image indices have the visits of the escape collar, and every weight with `ImageEndWeight`: for
  every stage, residually many parameters make every nonstationary strip of the end equation at
  `(insert edge s, true)` regular in a realized chart. The equation is read in its exact final frame (zero
  Hamiltonian, time-dependent structure), and regularity is transported back to the original frame.
* `imageEndWeightCap : ImageEndWeightCap G φ edge hR` — below a cap depending on the height and the collar, every
  weight has the image-end weight property for every end family.

Both are ∀-forms: no height selector is invoked.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- **Residual regularity of the outgoing-image ends** (frozen statement of `Interfaces.lean`, no hypothesis). -/
theorem imageEndResidualRegularity : ImageEndResidualRegularity G φ edge hR :=
  imageEndResidualRegularity_of_packages G φ edge hR (imageJointCentres G φ edge hR)
    (imageFinalResidual G φ edge hR) (Transport.imageFrameTransport G φ edge hR)

/-- **The weight cap of the outgoing-image ends** (frozen statement of `Interfaces.lean`, no hypothesis). -/
theorem imageEndWeightCap : ImageEndWeightCap G φ edge hR :=
  imageEndWeightCap_of_sections G φ edge hR (imageUniformSections G φ edge hR)

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndResidualRegularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms imageEndResidualRegularity

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms imageEndWeightCap

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
