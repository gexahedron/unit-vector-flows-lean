module

public import JainFirst.Pairwise.NativeCylindricalGraphIncoming
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreWeights
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass

/-!
# Original full-dart classes in the actual cylindrical ends

The map on classes is the literal full-dart reindexing followed by insertion
at the actual constructed crossing. Both original boundary labels are
preserved. The actual outgoing and incoming strip identifications have this
same physical map, so their signed classes, including both open ends, obey
the corresponding integral naturality square.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.SplitProduct Floer.V4 GraphTrace
  NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "Ambient" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "Full" => (Dart E → UnitSphere)

/-- Insert every original dart into the actual fibre using the constructed
coordinate map; no ambient end identification is supplied. -/
def fullEndInclusion (σ : ℝ → ℝ) (x : ℝ) : TopCat.of Full ⟶ TopCat.of Ambient :=
  TopCat.ofHom (coordinatesC edge) ≫ NativeCylindricalDiagonal.Fibre.fibreInclusion σ x

theorem fullEndInclusion_apply (σ : ℝ → ℝ) (x : ℝ) (p : Full) :
    fullEndInclusion edge σ x p =
      NativeCylindricalDiagonal.Fibre.compactInsertion (cobordismFixedPlanarParam σ x)
        (coordinates edge p) := rfl

section Generic

variable {R : ℝ} (hR : 0 < R) (σ : ℝ → ℝ) (x : ℝ)
  (L₀ L₁ : Set (Dart E → UnitSphere)) (rest : Set (RemainingDart edge → UnitSphere))
  (hU : NativeCylindricalDiagonal.Fibre.compactUpper hR rest
    (cobordismFixedPlanarParam σ x) = compactSupport edge L₁)

include hU in
/-- Both original labels are preserved separately by the full insertion.
The concrete end applications discharge the upper-support equality. -/
theorem fullEndInclusion_labels : ∀ i : Bool,
    MapsTo (fullEndInclusion edge σ x) (stripLabels L₀ L₁ i)
      (stripLabels (cobordismFixedBoundaryLower σ (compactSupport edge L₀))
        (cobordismFixedBoundaryUpper hR rest) i) := by
  intro i
  cases i
  · intro p hp
    exact ⟨⟨x, rfl⟩, (coordinates_mem_compactSupport edge L₀ p).mpr hp⟩
  · intro p hp
    change coordinates edge p ∈ NativeCylindricalDiagonal.Fibre.compactUpper hR rest
      (cobordismFixedPlanarParam σ x)
    rw [hU]
    exact (coordinates_mem_compactSupport edge L₁ p).mpr hp

/-- Push forward the original entire signed labelled integral class. -/
def fullEndClassMap :
    PolygonClass (TopCat.of Full) (stripLabels L₀ L₁) ⟶
      PolygonClass (TopCat.of Ambient)
        (stripLabels (cobordismFixedBoundaryLower σ (compactSupport edge L₀))
          (cobordismFixedBoundaryUpper hR rest)) :=
  PolygonClass.map (X := TopCat.of Full) (Y := TopCat.of Ambient) (stripLabels L₀ L₁)
    (stripLabels (cobordismFixedBoundaryLower σ (compactSupport edge L₀))
      (cobordismFixedBoundaryUpper hR rest))
    (fullEndInclusion edge σ x) id (fullEndInclusion_labels edge hR σ x L₀ L₁ rest hU)

private theorem signedClass_congr {X : Type} [TopologicalSpace X]
    (L : Bool → Set X) (F H : C(ChordInterval × ChordInterval, X))
    (hF₀ : ∀ s, F (s, chordStart) ∈ L false)
    (hF₁ : ∀ s, F (s, chordFinish) ∈ L true)
    (hH₀ : ∀ s, H (s, chordStart) ∈ L false)
    (hH₁ : ∀ s, H (s, chordFinish) ∈ L true) (h : F = H) :
    signedSquareClass L false true F hF₀ hF₁ =
      signedSquareClass L false true H hH₀ hH₁ := by
  cases h
  rfl

end Generic

section ActualEnds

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

/-- The literal full-dart outgoing class map into the same actual cylinder. -/
def outgoingEndClassMap :
    PolygonClass (TopCat.of Full) (stripLabels L₀ (originalUpper (R := R) edge s 0)) ⟶
      PolygonClass (TopCat.of Ambient)
        (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile C₀)
          (cobordismFixedBoundaryUpper hR Rest)) :=
  fullEndClassMap edge hR W.outgoingProfile W.outgoingCrossing L₀
    (originalUpper (R := R) edge s 0) Rest (outgoing_compactUpper edge W s)

/-- The literal full-dart incoming class map, with the original proper
stage needed for the torus fibre identification. -/
def incomingEndClassMap (i : Fin 2) :
    PolygonClass (TopCat.of Full) (stripLabels L₀ (originalUpper (R := R) edge s i.succ)) ⟶
      PolygonClass (TopCat.of Ambient)
        (stripLabels (cobordismFixedBoundaryLower W.incomingProfile C₀)
          (cobordismFixedBoundaryUpper hR Rest)) :=
  fullEndClassMap edge hR W.incomingProfile (NativeCylindricalActualEnds.incomingParameter W i)
    L₀ (originalUpper (R := R) edge s i.succ) Rest (incoming_compactUpper edge W s he i)

section Outgoing

variable {input output : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a 0)
  (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s 0))}

local notation "hP₀" => originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s 0)
local notation "fi" => fullChord edge (P (endIndex edge s 0)) hP₀ L₀
  (originalUpper (R := R) edge s 0) input
local notation "fo" => fullChord edge (P (endIndex edge s 0)) hP₀ L₀
  (originalUpper (R := R) edge s 0) output
local notation "c" => cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing

/-- The actual outgoing homeomorphism carries the complete physical map
by exactly the full-dart fibre inclusion. -/
theorem outgoingGraphStrip_map (u : Strip (P (endIndex edge s 0)) fi fo) :
    (outgoingGraphStripHomeomorph edge hRef upper hUpper W s a L₀ u).map =
      (fullEndInclusion edge W.outgoingProfile W.outgoingCrossing).hom.comp u.map := by
  ext z : 1
  change NativeCylindricalDiagonal.Fibre.compactInsertion c
    ((upperStripHomeomorph edge (Q 0) C₀ _ _ (outgoing_compactUpper edge W s).symm
      (compactStrip edge (P (endIndex edge s 0)) hP₀ L₀
        (originalUpper (R := R) edge s 0) u)).map z) = _
  rw [upperStripHomeomorph_map]
  rfl

/-- The original outgoing signed class, including both open chord ends,
maps along the same actual full-dart fibre inclusion. -/
theorem outgoingGraphStrip_polygonClass (u : Strip (P (endIndex edge s 0)) fi fo) :
    (outgoingGraphStripHomeomorph edge hRef upper hUpper W s a L₀ u).polygonClass =
      outgoingEndClassMap edge W s L₀ u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  exact (signedClass_congr _ _ _ _ _ _ _
    (outgoingGraphStrip_map edge hRef upper hUpper W s a L₀ u)).trans
      (signedSquareClass_map _ _ false true u.map u.atLower u.atUpper
        (fullEndInclusion edge W.outgoingProfile W.outgoingCrossing) id
        (fullEndInclusion_labels edge hR W.outgoingProfile W.outgoingCrossing L₀
          (originalUpper (R := R) edge s 0) Rest (outgoing_compactUpper edge W s))).symm

end Outgoing

section Incoming

variable (i : Fin 2)
  {input output : HamiltonianChord (actualCompactEnds edge hRef upper hUpper s a i.succ)
    (compactSupport edge L₀) (compactSupport edge (originalUpper (R := R) edge s i.succ))}

local notation "hPᵢ" => originalFinalData_hamiltonian hRef upper hUpper a (endIndex edge s i.succ)
local notation "fi" => fullChord edge (P (endIndex edge s i.succ)) hPᵢ L₀
  (originalUpper (R := R) edge s i.succ) input
local notation "fo" => fullChord edge (P (endIndex edge s i.succ)) hPᵢ L₀
  (originalUpper (R := R) edge s i.succ) output
local notation "x" => NativeCylindricalActualEnds.incomingParameter W i
local notation "c" => cobordismFixedPlanarParam W.incomingProfile x

/-- The complete original incoming diagonal map is inserted at its
actual chosen complex crossing, including the original open ends. -/
theorem incomingGraphStrip_map (u : Strip (P (endIndex edge s i.succ)) fi fo) :
    (incomingGraphStripHomeomorph edge hRef upper hUpper W s he a L₀ i u).map =
      (fullEndInclusion edge W.incomingProfile x).hom.comp u.map := by
  ext z : 1
  change NativeCylindricalDiagonal.Fibre.compactInsertion c
    ((upperStripHomeomorph edge (Q i.succ) C₀ _ _ (incoming_compactUpper edge W s he i).symm
      (compactStrip edge (P (endIndex edge s i.succ)) hPᵢ L₀
        (originalUpper (R := R) edge s i.succ) u)).map z) = _
  rw [upperStripHomeomorph_map]
  rfl

/-- The original incoming signed class has the exact integral
pushforward under the full-dart insertion, with both labels preserved. -/
theorem incomingGraphStrip_polygonClass (u : Strip (P (endIndex edge s i.succ)) fi fo) :
    (incomingGraphStripHomeomorph edge hRef upper hUpper W s he a L₀ i u).polygonClass =
      incomingEndClassMap edge W s he L₀ i u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  exact (signedClass_congr _ _ _ _ _ _ _
    (incomingGraphStrip_map edge hRef upper hUpper W s he a L₀ i u)).trans
      (signedSquareClass_map _ _ false true u.map u.atLower u.atUpper
        (fullEndInclusion edge W.incomingProfile x) id
        (fullEndInclusion_labels edge hR W.incomingProfile x L₀
          (originalUpper (R := R) edge s i.succ) Rest (incoming_compactUpper edge W s he i))).symm

end Incoming

end ActualEnds

end JainFirst.Pairwise.NativeCylindricalGraph
