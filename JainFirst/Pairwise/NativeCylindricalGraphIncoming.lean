module

public import JainFirst.Pairwise.NativeCylindricalGraphEnds

/-! The two original full-dart graph ends, as complete incoming diagonal
carriers in the same constructed cylinder and the same proper stage. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.SplitProduct Floer.V4 GraphTrace
  NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (he : edge ∉ s) (a : Dart E → Vec3)
  (L₀ : Set (Dart E → UnitSphere)) (i : Fin 2)

local notation "A" => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "Q" => actualCompactEnds edge hRef upper hUpper s a
local notation "P" => originalFinalData hRef upper hUpper a
local notation "C₀" => compactSupport edge L₀
local notation "Rest" => remainingStage edge s
local notation "x" => NativeCylindricalActualEnds.incomingParameter W i
local notation "c" => cobordismFixedPlanarParam W.incomingProfile x

omit [Fintype E] in
include he in
/-- Both incoming literal supports retain precisely the original proper graph stage. -/
theorem incoming_compactUpper :
    NativeCylindricalDiagonal.Fibre.compactUpper hR Rest c =
      compactSupport edge (originalUpper (R := R) edge s i.succ) := by
  rw [NativeCylindricalActualEnds.incomingParameter_point]
  exact selected_compactUpper edge W s he i.succ

/-- Every original full-dart end chord gives every chord in that whole actual fibre. -/
def incomingGraphChordEquiv :
    HamiltonianChord (P (endIndex edge s i.succ)) L₀
      (originalUpper (R := R) edge s i.succ) ≃
      {z : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile C₀)
        (cobordismFixedBoundaryUpper hR Rest) // (z.val chordStart).1.1 = c} :=
  (chordEquiv edge (P (endIndex edge s i.succ))
      (originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s i.succ))
      L₀ (originalUpper (R := R) edge s i.succ)).symm.trans
    ((upperChordEquiv edge (Q i.succ) C₀
      (compactSupport edge (originalUpper (R := R) edge s i.succ))
      (NativeCylindricalDiagonal.Fibre.compactUpper hR Rest c)
      (incoming_compactUpper edge W s he i).symm).trans
      (NativeCylindricalActualEnds.incomingChordEquiv edge hRef upper hUpper W s a C₀ Rest i))

def incomingCompactChord (z : HamiltonianChord
    (actualCompactEnds edge hRef upper hUpper s a i.succ)
    (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s i.succ))) :
    HamiltonianChord (Q i.succ) C₀ (NativeCylindricalDiagonal.Fibre.compactUpper hR Rest c) :=
  upperChordEquiv edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm z

def incomingGraphChord (z : HamiltonianChord
    (actualCompactEnds edge hRef upper hUpper s a i.succ)
    (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s i.succ))) :
    HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile C₀)
      (cobordismFixedBoundaryUpper hR Rest) :=
  NativeCylindricalActualEnds.incomingChord edge hRef upper hUpper W s a C₀ Rest i
    (incomingCompactChord edge hRef upper hUpper W s he a L₀ i z)

variable {input output : HamiltonianChord
  (actualCompactEnds edge hRef upper hUpper s a i.succ)
  (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s i.succ))}

local notation "hPᵢ" => originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s i.succ)
local notation "fi" => fullChord edge (P (endIndex edge s i.succ)) hPᵢ L₀
  (originalUpper (R := R) edge s i.succ) input
local notation "fo" => fullChord edge (P (endIndex edge s i.succ)) hPᵢ L₀
  (originalUpper (R := R) edge s i.succ) output
local notation "ai" => incomingGraphChord edge hRef upper hUpper W s he a L₀ i input
local notation "ao" => incomingGraphChord edge hRef upper hUpper W s he a L₀ i output

/-- Both complete original incoming diagonal strip spaces, with their original equations. -/
def incomingGraphStripHomeomorph : Strip (P (endIndex edge s i.succ)) fi fo ≃ₜ Strip A ai ao :=
  (stripHomeomorph edge (P (endIndex edge s i.succ)) hPᵢ L₀
      (originalUpper (R := R) edge s i.succ)).symm.trans
    ((upperStripHomeomorph edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm).trans
      (NativeCylindricalActualEnds.incomingStripHomeomorph edge hRef upper hUpper W s a C₀ Rest i))

/-- The native translation quotient retains the same real translation action. -/
def incomingGraphModuliHomeomorph : StripModuli fi fo ≃ₜ StripModuli ai ao :=
  (moduliHomeomorph edge (P (endIndex edge s i.succ)) hPᵢ L₀
      (originalUpper (R := R) edge s i.succ)).symm.trans
    ((upperModuliHomeomorph edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm).trans
      (NativeCylindricalActualEnds.incomingModuliHomeomorph edge hRef upper hUpper W s a C₀ Rest i))

/-- The complete original isolated diagonal carriers, without regularity or finiteness inputs. -/
def incomingGraphIsolatedHomeomorph : IsolatedStrip fi fo ≃ₜ IsolatedStrip ai ao :=
  (isolatedStripHomeomorph edge (P (endIndex edge s i.succ)) hPᵢ L₀
      (originalUpper (R := R) edge s i.succ)).symm.trans
    ((upperIsolatedHomeomorph edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm).trans
      (NativeCylindricalActualEnds.incomingIsolatedHomeomorph edge hRef upper hUpper W s a C₀ Rest i))

end JainFirst.Pairwise.NativeCylindricalGraph
