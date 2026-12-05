module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Main

/-!
# Audit of package T (agent `dtt`)

One enforced axiom guard per public theorem of `Diagonal/Transport/` (the standard three axioms only), and `example`s:
the frozen statement `EndFrameTransport` (`Diagonal/Interfaces.lean:268`) is proved with no further hypothesis; the
norm hypothesis of the generic final-frame transport holds for every datum on a sphere product.
-/

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport

set_option autoImplicit false

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.exists_family_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.exists_family_derivative_bound

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.chordFrameNormBound_of_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.chordFrameNormBound_of_sphereProduct

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.closedStrip_mem_nhds_of_mem_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.closedStrip_mem_nhds_of_mem_openStrip

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.stripJet_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.stripJet_comp_equiv

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.mem_mappedPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.mem_mappedPlanes

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_ae

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_symm_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_symm_ae

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_stripJet

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_symm_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.planesTransport_symm_stripJet

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.compLpL_equiv_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.compLpL_equiv_surjective

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.mfderiv_apply_congr_point₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.mfderiv_apply_congr_point₂

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.modelChangeChart_frame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.modelChangeChart_frame_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.modelChangeChart_frame_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.modelChangeChart_frame_symm_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.modelChangeChart_sectionRealized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.modelChangeChart_sectionRealized

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.actualStripStateRegular_of_modelChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.actualStripStateRegular_of_modelChange

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.exists_mfderiv_comp_iff₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.exists_mfderiv_comp_iff₂

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.coordinateModelLinearEquiv_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.coordinateModelLinearEquiv_norm

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.coordinates_derivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.coordinates_derivative_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.assemble_derivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.assemble_derivative_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.coordinateTangentEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.coordinateTangentEquiv_apply

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.injective_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.injective_coordinates

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.injective_mfderiv_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.injective_mfderiv_coordinates

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.stripMap_coordinatesMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.stripMap_coordinatesMap

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.compactData_tangentEndomorphism_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.compactData_tangentEndomorphism_coordinates

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.compactData_stripResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.compactData_stripResidual

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.movedVertexBrane_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.movedVertexBrane_tangentAt_iff

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endStageBrane_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endStageBrane_tangentAt_iff

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.embeddingBrane_tangentAt_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.embeddingBrane_tangentAt_iff_exists

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.movedVertexBrane_tangentAt_iff_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.movedVertexBrane_tangentAt_iff_compact

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endStageBrane_tangentAt_iff_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endStageBrane_tangentAt_iff_compact

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endFrameTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endFrameTransport

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- Package T is proved with no hypothesis beyond the section binders of the frozen statement. -/
example : EndFrameTransport G φ edge hR :=
  endFrameTransport G φ edge hR

/-- The norm hypothesis of the generic final-frame transport holds for every datum on `Dart E → S²`. -/
example (P : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))) :
    ∃ K : ℝ, 0 < K ∧ JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.ChordFrameNormBound P
      (JainFirst.Floer.sphereProductForm_isSymplectic (Dart E)) K :=
  chordFrameNormBound_of_sphereProduct P

end Examples

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
