module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry

/-!
# The paper's planar end arguments on the retained actual members

The constant-boundary, constant-projection and forbidden-direction results
are instantiated on the same `retainedData hQ W p s b`, buffered window and
original graph labels. They cover the complete native strip carrier and
the whole compactified source. No regular parameter or strip count is an
input, and no new height, end family or cylindrical family is selected.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "L" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Rest" => remainingStage edge s
local notation "A" => retainedData hQ W p s b
local notation "F" => retainedFamily hQ W p s

section Incoming

variable {input output : HamiltonianChord (retainedData hQ W p s b)
  (cobordismFixedBoundaryLower (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
  (cobordismFixedBoundaryUpper hR (remainingStage edge s))}

/-- Equal planar end coordinates force the entire projected lower side
of every incoming strip of the actual member to be constant. -/
theorem retainedData_incoming_lower_constant (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map (q, chordStart)).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalAlignedEnds.incoming_lower_constant F b L Rest u he

/-- The complete compactified incoming strip stays in the end fibre
whenever its two original chords have equal planar coordinates. -/
theorem retainedData_incoming_constant_projection (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalAlignedEnds.incoming_constant_projection F b L Rest u he

/-- No incoming strip can have negative end over the torus crossing and
positive end over the antidiagonal crossing. The native output is the
negative longitudinal end. This also applies at every proper stage. -/
theorem retainedData_incoming_forbidden_empty
    (hnegative : (output.val chordStart).1.1.re = (WB).torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = (WB).antidiagonalCrossing) :
    IsEmpty (Strip A input output) :=
  NativeCylindricalAlignedEnds.incoming_forbidden_empty F b L Rest hnegative hpositive

end Incoming

section Outgoing

variable {input output : HamiltonianChord (retainedData hQ W p s b)
  (cobordismFixedBoundaryLower (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
  (cobordismFixedBoundaryUpper hR (remainingStage edge s))}

/-- Every outgoing strip of every actual retained member has constant
projection on the whole compactified source. -/
theorem retainedData_outgoing_constant_projection (u : Strip A input output) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalAlignedEnds.outgoing_constant_projection F b L Rest u

/-- The outgoing constant is the unique actual crossing of the same
buffered test curve, with the original height normalization. -/
theorem retainedData_outgoing_projection_eq_crossing (u : Strip A input output) :
    ∀ q, (u.map q).1.1 =
      (⟨(WB).outgoingCrossing, -4 * R * horizontalTraceRotation.im⟩ : ℂ) :=
  NativeCylindricalAlignedEnds.outgoing_projection_eq_crossing F b L Rest u

end Outgoing

end JainFirst.Unconditional.CylindricalAlignedMembers
