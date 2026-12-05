module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Assembly

/-!
# Audit of the image-end survey modules (agent `ier`)

One enforced axiom guard per public theorem of `ImageEnd/` (standard three axioms only), and `example`s showing
that package CT holds with no further hypothesis, that the action follows from the three open packages JC, RR, FT,
that the image part of the weight cap follows from package SA, and that at the retained data of
`retainedEscapeCollar` (a non-vacuity corollary only: it re-invokes the height selector) the hypotheses of the
action other than the weight are supplied by proved theorems.
-/

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.coe_movedVertexEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.coe_movedVertexEmbedding

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.movedVertexEmbedding_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.movedVertexEmbedding_isLagrangian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.range_movedVertexEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.range_movedVertexEmbedding

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.coe_imageUpperEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.coe_imageUpperEmbedding

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageUpperEmbedding_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageUpperEmbedding_isLagrangian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.range_imageUpperEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.range_imageUpperEmbedding

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_strip_of_sets_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_strip_of_sets_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_finalStrip_of_endStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.exists_finalStrip_of_endStrip

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageChordTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageChordTransport

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndResidualRegularity_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndResidualRegularity_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndWeightCap_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndWeightCap_of_sections

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndRegular_allStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEndRegular_allStages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEnd_hypotheses_at_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEnd_hypotheses_at_height

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEnd_at_height_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageEnd_at_height_of_packages

section Examples

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

example : ImageChordTransport G φ edge hR := imageChordTransport G φ edge hR
example (hJC : ImageJointCentres G φ edge hR) (hRR : ImageFinalResidual G φ edge hR)
    (hFT : ImageFrameTransport G φ edge hR) : ImageEndResidualRegularity G φ edge hR :=
  imageEndResidualRegularity_of_packages G φ edge hR hJC hRR hFT
example (hSA : ImageUniformSections G φ edge hR) : ImageEndWeightCap G φ edge hR :=
  imageEndWeightCap_of_sections G φ edge hR hSA

/-- Non-vacuity of the hypotheses (not a source of the height): at the data of `retainedEscapeCollar` at the
manuscript structures, the image visits of every end family over every collar inside the escape neighbourhood
are supplied by `escapeNeighbourhood`. -/
example : ∃ a : Dart E → Vec3, ∃ N : Set (Dart E → UnitSphere),
    N ∈ nhdsSet (endChordStarts G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a) ∧
    ∀ U ⊆ N, EndCollar G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U →
      ∀ Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge)
          (manuscriptUpper_compatible hR edge) a U,
        ∀ (p : JainFirst.Analysis.HilbertParameters) (s : Finset E),
          EndVisits G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge)
            (manuscriptUpper_compatible hR edge) hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s) := by
  obtain ⟨a, hEnd, hFinite, -⟩ := retainedEscapeCollar G φ edge
    (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR
  obtain ⟨N, hN, h⟩ := imageEnd_hypotheses_at_height G φ edge hR a hEnd hFinite
  exact ⟨a, N, hN, h⟩

end Examples

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
