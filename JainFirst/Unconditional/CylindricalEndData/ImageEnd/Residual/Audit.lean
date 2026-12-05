module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.Main
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly

/-!
# Audit of package RR (agent `irr`)

One enforced axiom guard per public theorem of `ImageEnd/Residual/` (standard three axioms only), and `example`s
showing that the frozen statement `ImageFinalResidual` holds with no further hypothesis and that, with it, the action
`ImageEndResidualRegularity` follows from the two remaining packages JC and FT alone.
-/

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.norm_mvfderiv_cobordismFixedBoundary_sphereProductInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.norm_mvfderiv_cobordismFixedBoundary_sphereProductInclusion

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.residual_of_sphereAtlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Residual.residual_of_sphereAtlas

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_endChord_finish_eq_of_finalChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_endChord_finish_eq_of_finalChord

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageFinalResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageFinalResidual

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- Package RR, the frozen statement, with no further hypothesis. -/
example : ImageFinalResidual G φ edge hR := imageFinalResidual G φ edge hR

/-- With RR proved, the action follows from the packages JC and FT alone. -/
example (hJC : ImageJointCentres G φ edge hR) (hFT : ImageFrameTransport G φ edge hR) :
    ImageEndResidualRegularity G φ edge hR :=
  imageEndResidualRegularity_of_packages G φ edge hR hJC (imageFinalResidual G φ edge hR) hFT

end Examples

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
