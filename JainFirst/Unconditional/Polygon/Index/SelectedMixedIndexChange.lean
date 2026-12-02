module

public import JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
public import JainFirst.Unconditional.Polygon.Index.GraphDiscWinding
public import JainFirst.SquareThomWinding
import all JainFirst.Unconditional.Polygon.Index.GraphChordPrisms
import all JainFirst.Unconditional.Polygon.Index.RelativeClass
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
import all JainFirst.SquareThomWinding

/-! The integer index of the actual selected strips and its change under a
change of normalized class, for every ordered pair of decorated labels. -/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1800

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)
  (a : V5.Native.HamiltonianSeedParameters)

local notation "D" => selectedGeometry G φ a
local notation "L" => V2.decoratedLabels G
local notation "M" => TopCat.of (Dart E → UnitSphere)
local notation "labels" => (![X, Y] : Fin 2 → Option V2.Label)
local notation "BClass" => PolygonClass M L

/-- The two fixed chord terms in the actual unary class index. -/
theorem selectedStripRawClassIndex_eq_chordIndex
    (input output : (D).Generators X Y) (B : BClass) :
    selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output B =
      roundGraphWinding G φ B +
        (selectedChordIndex G φ X Y a input - selectedChordIndex G φ X Y a output) := by
  rw [selectedRawClassIndex, relativeClassIndex, Fin.sum_univ_one]
  rfl

/-- On a capped representative, the chord prisms cancel against the chord
grading normalization, leaving the two reference cap indices. -/
theorem selectedStripRawClassIndex_eq_of_cappedWinding
    (input output : (D).Generators X Y) (B : BClass) (k : ℤ)
    (hw : roundGraphWinding G φ B =
      k + referenceChordPrismWinding G φ X Y (selectedHeightChord G φ X Y a input) -
        referenceChordPrismWinding G φ X Y (selectedHeightChord G φ X Y a output)) :
    selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output B =
      k + selectedReferenceCapIndex G φ X Y a output -
        selectedReferenceCapIndex G φ X Y a input := by
  have h := selectedRawClassIndex_eq_of_winding G φ a labels
    (unaryInputs D X Y input) output B k (by
      rw [Fin.sum_univ_one]
      exact hw)
  rw [Fin.sum_univ_one] at h
  exact h

/-- At fixed ordered ends, the affine index difference is the winding on the
change of signed class. -/
theorem selectedStripRawClassIndex_sub
    (input output : (D).Generators X Y) (B C : BClass) :
    selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output B -
      selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output C =
        roundGraphWinding G φ (B - C) := by
  rw [selectedStripRawClassIndex_eq_chordIndex G φ X Y a input output B,
    selectedStripRawClassIndex_eq_chordIndex G φ X Y a input output C, map_sub]
  abel

/-- The change under a disc attachment is the Maslov number of the literal
disc class on its decorated label. -/
theorem selectedStripRawClassIndex_attachDisc (hc : G.Cubic)
    (input output : (D).Generators X Y) (B : BClass)
    (T : Option V2.Label) (β : DiscClass (L T)) :
    selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output
      (B + PolygonClass.disc (X := M) L T β) =
        selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output B +
          PaperFaithful.decoratedMaslov G hc T β := by
  rw [← roundGraphWinding_disc_eq_decoratedMaslov G φ hc T β]
  exact relativeClassIndex_attachDisc D (roundGraphWinding G φ)
    (fun p q ↦ selectedChordIndex G φ p q a) labels (unaryInputs D X Y input) output B T β

local notation "Iₛ" => sphereProductModel (Dart E)

variable {input output : (selectedGeometry G φ a).Generators X Y}

/-- The closed class of two actual strips with identical ordered ends, using
their two compactified squares and the original decorated boundary labels. -/
@[expose] def selectedStripClosedClassDifference
    (u v : Floer.Strip (I := Iₛ) ((D).pairData X Y) input output) :
    (PolygonClass.boundary (X := M) L).ker :=
  closedSignedSquareDifference (X := M) L X Y u.map v.map
    u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm)

theorem selectedStripClosedClassDifference_val
    (u v : Floer.Strip (I := Iₛ) ((D).pairData X Y) input output) :
    (selectedStripClosedClassDifference G φ X Y a u v).val =
      stripClassWithLabels D X Y u - stripClassWithLabels D X Y v := by
  change signedSquareClass L X Y u.map u.atLower u.atUpper -
      signedSquareClass L X Y v.map v.atLower v.atUpper = _
  rw [signedSquareClass_eq_stripClassWithLabels D X Y u,
    signedSquareClass_eq_stripClassWithLabels D X Y v]

/-- The marked ends of the two literal signed square classes cancel. -/
theorem selectedStripClassDifference_boundary_eq_zero
    (u v : Floer.Strip (I := Iₛ) ((D).pairData X Y) input output) :
    PolygonClass.boundary (X := M) L
      (stripClassWithLabels D X Y u - stripClassWithLabels D X Y v) = 0 := by
  rw [← selectedStripClosedClassDifference_val G φ X Y a u v]
  exact (selectedStripClosedClassDifference G φ X Y a u v).property

/-- Substitute the full-index readouts from the realized selected strip
charts to obtain the determinant winding of their closed class. -/
theorem selectedStripIndex_sub_eq_closedWinding
    (u v : Floer.Strip (I := Iₛ) ((D).pairData X Y) input output)
    {i₀ i₁ : ℤ}
    (hu : i₀ = selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output
      (stripClassWithLabels D X Y u))
    (hv : i₁ = selectedRawClassIndex G φ a 1 labels (unaryInputs D X Y input) output
      (stripClassWithLabels D X Y v)) :
    i₀ - i₁ = roundGraphWinding G φ (selectedStripClosedClassDifference G φ X Y a u v).val := by
  rw [hu, hv, selectedStripRawClassIndex_sub, selectedStripClosedClassDifference_val]

/-- If two actual strips differ by a labelled disc, the closed class gives
exactly that disc's decorated Maslov shift. -/
theorem selectedStripClosedClassDifference_winding_eq_disc (hc : G.Cubic)
    (u v : Floer.Strip (I := Iₛ) ((D).pairData X Y) input output)
    (T : Option V2.Label) (β : DiscClass (L T))
    (hClass : stripClassWithLabels D X Y v =
      stripClassWithLabels D X Y u + PolygonClass.disc (X := M) L T β) :
    roundGraphWinding G φ (selectedStripClosedClassDifference G φ X Y a v u).val =
      PaperFaithful.decoratedMaslov G hc T β := by
  rw [selectedStripClosedClassDifference_val, hClass, add_sub_cancel_left,
    roundGraphWinding_disc_eq_decoratedMaslov G φ hc T β]

end JainFirst.Unconditional.Polygon.Index
