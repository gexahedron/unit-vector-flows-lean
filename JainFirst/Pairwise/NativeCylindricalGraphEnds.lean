module

public import JainFirst.Pairwise.NativeCylindricalGraphWeights
public import JainFirst.Pairwise.NativeCylindricalActualEndCounts

/-!
# Original graph end carriers in the constructed cylindrical datum

The compact lower label is the reindexing of one fixed full-dart support.
The upper labels are the original stages and the actual outgoing sphere.
Their literal support equalities are proved by the selected-edge geometry.
The actual datum and all three original end equations retain the identical
reference family and height parameter.  These maps identify complete native
carriers; selecting an admissible regular perturbation is a separate task.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.SplitProduct Floer.V4 GraphTrace
  NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

/-- Equality of literal upper supports changes only the boundary proof of a chord. -/
def upperChordEquiv (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U') :
    HamiltonianChord P L U ≃ HamiltonianChord P L U' := by
  subst U'
  exact Equiv.refl _

theorem upperChordEquiv_val (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U') (c : HamiltonianChord P L U) :
    (upperChordEquiv edge P L U U' h c).val = c.val := by
  subst U'
  rfl

/-- Relabelling equal supports retains the entire original strip and its topology. -/
def upperStripHomeomorph (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {input output : HamiltonianChord P L U} :
    Strip P input output ≃ₜ Strip P
      (upperChordEquiv edge P L U U' h input) (upperChordEquiv edge P L U U' h output) := by
  subst U'
  exact Homeomorph.refl _

/-- Relabelling does not alter any value of the compactified physical map. -/
theorem upperStripHomeomorph_map (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {input output : HamiltonianChord P L U} (u : Strip P input output) :
    (upperStripHomeomorph edge P L U U' h u).map = u.map := by
  subst U'
  rfl

theorem upperStripHomeomorph_nonstationary_iff (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {input output : HamiltonianChord P L U} (u : Strip P input output) :
    (upperStripHomeomorph edge P L U U' h u).Nonstationary ↔ u.Nonstationary := by
  subst U'
  rfl

def upperModuliHomeomorph (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {input output : HamiltonianChord P L U} :
    StripModuli input output ≃ₜ StripModuli
      (upperChordEquiv edge P L U U' h input) (upperChordEquiv edge P L U U' h output) := by
  subst U'
  exact Homeomorph.refl _

@[simp] theorem upperModuliHomeomorph_mk (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {input output : HamiltonianChord P L U} (u : Strip P input output)
    (hu : u.Nonstationary) :
    upperModuliHomeomorph edge P L U U' h (Quotient.mk _ ⟨u, hu⟩) =
      Quotient.mk _ ⟨upperStripHomeomorph edge P L U U' h u,
        (upperStripHomeomorph_nonstationary_iff edge P L U U' h u).mpr hu⟩ := by
  subst U'
  rfl

def upperIsolatedHomeomorph (P : StripData (compactForm edge))
    (L U U' : Set (Compact edge)) (h : U = U')
    {input output : HamiltonianChord P L U} :
    IsolatedStrip input output ≃ₜ IsolatedStrip
      (upperChordEquiv edge P L U U' h input) (upperChordEquiv edge P L U U' h output) := by
  subst U'
  exact Homeomorph.refl _

variable {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (he : edge ∉ s) (a : Dart E → Vec3)
  (L₀ : Set (Dart E → UnitSphere))

local notation "A" => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "Q" => actualCompactEnds edge hRef upper hUpper s a
local notation "P" => originalFinalData hRef upper hUpper a
local notation "C₀" => compactSupport edge L₀
local notation "Rest" => remainingStage edge s

/-- Every original outgoing full-dart chord gives every original outgoing cylinder chord. -/
def outgoingGraphChordEquiv :
    HamiltonianChord (P (endIndex edge s 0)) L₀ (originalUpper (R := R) edge s 0) ≃
      HamiltonianChord A (cobordismFixedBoundaryLower W.outgoingProfile C₀)
        (cobordismFixedBoundaryUpper hR Rest) :=
  (chordEquiv edge (P (endIndex edge s 0))
      (originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s 0))
      L₀ (originalUpper (R := R) edge s 0)).symm.trans
    ((upperChordEquiv edge (Q 0) C₀
      (compactSupport edge (originalUpper (R := R) edge s 0))
      (NativeCylindricalDiagonal.Fibre.compactUpper hR Rest
        (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing))
      (outgoing_compactUpper edge W s).symm).trans
      (NativeCylindricalActualEnds.outgoingChordEquiv edge hRef upper hUpper W s a C₀ Rest))

/-- The literal compact representative used for the outgoing carrier comparison. -/
def outgoingCompactChord (c : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a 0)
    (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s 0))) :
    HamiltonianChord (Q 0) C₀
      (NativeCylindricalDiagonal.Fibre.compactUpper hR Rest
        (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing)) :=
  upperChordEquiv edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm c

def outgoingGraphChord (c : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a 0)
    (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s 0))) :
    HamiltonianChord A (cobordismFixedBoundaryLower W.outgoingProfile C₀)
      (cobordismFixedBoundaryUpper hR Rest) :=
  NativeCylindricalActualEnds.outgoingChord edge hRef upper hUpper W s a C₀ Rest
    (outgoingCompactChord edge hRef upper hUpper W s a L₀ c)

section OutgoingStrips

variable {input output : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a 0)
  (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s 0))}

local notation "hP₀" => originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s 0)
local notation "fi" => fullChord edge (P (endIndex edge s 0)) hP₀ L₀
  (originalUpper (R := R) edge s 0) input
local notation "fo" => fullChord edge (P (endIndex edge s 0)) hP₀ L₀
  (originalUpper (R := R) edge s 0) output
local notation "ai" => outgoingGraphChord edge hRef upper hUpper W s a L₀ input
local notation "ao" => outgoingGraphChord edge hRef upper hUpper W s a L₀ output

/-- The outgoing original full graph equation and the full cylindrical strip space. -/
def outgoingGraphStripHomeomorph : Strip (P (endIndex edge s 0)) fi fo ≃ₜ Strip A ai ao :=
  (stripHomeomorph edge (P (endIndex edge s 0)) hP₀ L₀
      (originalUpper (R := R) edge s 0)).symm.trans
    ((upperStripHomeomorph edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm).trans
      (NativeCylindricalActualEnds.outgoingStripHomeomorph edge hRef upper hUpper W s a C₀ Rest))

/-- The original quotient by the same real translation action. -/
def outgoingGraphModuliHomeomorph : StripModuli fi fo ≃ₜ StripModuli ai ao :=
  (moduliHomeomorph edge (P (endIndex edge s 0)) hP₀ L₀
      (originalUpper (R := R) edge s 0)).symm.trans
    ((upperModuliHomeomorph edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm).trans
      (NativeCylindricalActualEnds.outgoingModuliHomeomorph edge hRef upper hUpper W s a C₀ Rest))

/-- The whole actual isolated outgoing end carrier is preserved. -/
def outgoingGraphIsolatedHomeomorph : IsolatedStrip fi fo ≃ₜ IsolatedStrip ai ao :=
  (isolatedStripHomeomorph edge (P (endIndex edge s 0)) hP₀ L₀
      (originalUpper (R := R) edge s 0)).symm.trans
    ((upperIsolatedHomeomorph edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm).trans
      (NativeCylindricalActualEnds.outgoingIsolatedHomeomorph edge hRef upper hUpper W s a C₀ Rest))

end OutgoingStrips

end JainFirst.Pairwise.NativeCylindricalGraph
