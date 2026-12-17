module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Pairwise.NativeCylindricalAlignedChords

/-!
# Finite complete chord carriers of the retained actual members

These are the original graph labels and the literal data `retainedData` of
the retained family. The seed finiteness is read from the same `EndMembers`
at parameter zero. The identity on complete chord paths transfers it to
every pair of parameters without selecting a height, a weight or a member.
No finiteness of any strip carrier is asserted.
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

include hQ in
private theorem seed_completeChords_finite (i : Finset E × Bool) :
    Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
      G.vertexConstraint
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))) := by
  have h := (hQ 0 i).2.2.2.2.2.2.1
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

/-- Every actual retained member has a finite full outgoing carrier at
the same height and between the same original graph labels. -/
theorem retainedData_outgoing_chords_finite :
    Finite (HamiltonianChord A (cobordismFixedBoundaryLower (WB).outgoingProfile L)
      (cobordismFixedBoundaryUpper hR Rest)) :=
  (NativeCylindricalAlignedChords.seed_chords_finite_iff hRef upper hUpper F b _ _).mp
    (selectedHeight_outgoing_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (seed_completeChords_finite hQ) s)

/-- At every proper stage both incoming crossing fibres belong to the
same finite complete carrier, for every pair of retained parameters. -/
theorem retainedData_incoming_chords_finite (he : edge ∉ s) :
    Finite (HamiltonianChord A (cobordismFixedBoundaryLower (WB).incomingProfile L)
      (cobordismFixedBoundaryUpper hR Rest)) :=
  (NativeCylindricalAlignedChords.seed_chords_finite_iff hRef upper hUpper F b _ _).mp
    (selectedHeight_incoming_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (seed_completeChords_finite hQ) s he)

end JainFirst.Unconditional.CylindricalAlignedMembers
