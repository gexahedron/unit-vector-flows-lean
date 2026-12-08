module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Pairwise.NativeSelectedStageBubbleClasses
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClass

/-!
# The native unary realization of every original ordinary stage

The pair datum is literally `P.data s`, including the empty stage. Labels are
the original mixed-stage labels, the boundary structure is the actual frozen
round structure, and the disc indices are the actual determinant functions.
The full integral class is transported by the original `mixedStagePairClassMap`.
There is no new perturbation, weight, brane or regular member selection.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

open Floer _root_.JainFirst.Pairwise NativeInterface.V2 Extraction OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- The auxiliary geometry has the original global boundary-label carrier. -/
def geometry : NativeInterface.Geometry
    (form := sphereProductForm (Dart E)) (mixedStageLabels G) :=
  NativeRetainedUnaryGeometry.geometry (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E))

@[simp] theorem pairData : (geometry G φ P s).pairData none (some s) = P.data s := rfl

/-- The genuine marked-data input of extraction, on all unary labels. -/
theorem markedStripData : UnaryMarkedStripData (geometry G φ P s) :=
  NativeRetainedUnaryGeometry.markedStripData (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E))

include φ in
/-- All the original global labels are closed embedded compact branes. -/
theorem label_closed (j : Option (Finset E)) : IsClosed (mixedStageLabels G j) := by
  rw [← mixedStageLabelBrane_support G φ j]
  exact (mixedStageLabelBrane_valid G φ j).2.2.isClosed

/-- The original quotient topology, with the original full ordered chord paths. -/
def quotientHomeomorph (input output : mixedStageChord G (P.data s) s) :
    (geometry G φ P s).Moduli ![none, some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output ≃ₜ
      StripModuli input output :=
  NativeRetainedUnaryGeometry.quotientHomeomorph (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E)) none (some s) input output
    (label_closed G φ none) (label_closed G φ (some s))

/-- The full published native realization contract is discharged for the retained stage. -/
theorem realization : UnaryStripRealization (geometry G φ P s) none (some s) :=
  NativeRetainedUnaryGeometry.realization (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E)) none (some s)
    (label_closed G φ none) (label_closed G φ (some s))

/-- Fixed boundary structures on the actual global stage labels. -/
def boundaryStructure (_j : Option (Finset E)) :
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere) :=
  V4.potentialProductStructure (Dart E)

/-- At the lower time boundary this is the structure of the original datum. -/
theorem lower_structure (x : Dart E → UnitSphere) :
    (P.data s).complexStructure.tangentEndomorphism (0, x) =
      (boundaryStructure (E := E) none).toEndomorphism x :=
  roundBoundaryData G φ axes F aL P s 0 (Or.inl rfl) x

/-- At the upper time boundary this is the structure of the original datum. -/
theorem upper_structure (x : Dart E → UnitSphere) :
    (P.data s).complexStructure.tangentEndomorphism (1, x) =
      (boundaryStructure (some s)).toEndomorphism x :=
  roundBoundaryData G φ axes F aL P s 1 (Or.inr rfl) x

/-- The actual native determinant Maslov function on each original label. -/
def boundaryMaslov (j : Option (Finset E))
    (B : DiscClass (mixedStageLabels G j)) : ℤ :=
  mixedStageDiscMaslov G φ j B

theorem lower_maslov (B : DiscClass G.vertexConstraint) :
    boundaryMaslov G φ none B = nativeSelectedStageBoundaryMaslov G φ s false B := rfl

theorem upper_maslov (B : DiscClass (edgeStage s)) :
    boundaryMaslov G φ (some s) B = nativeSelectedStageBoundaryMaslov G φ s true B := rfl

/-- The literal original inclusion of the two boundary labels preserves the full strip class. -/
theorem class_transport {input output : mixedStageChord G (P.data s) s}
    (v : Floer.Strip (P.data s) input output) :
    mixedStagePairClassMap G s v.polygonClass =
      stripClassWithLabels (geometry G φ P s) none (some s) v := by
  rw [v.polygonClass_eq_signedSquareClass, ← signedSquareClass_eq_stripClassWithLabels]
  unfold mixedStagePairClassMap
  rw [signedSquareClass_map]
  rfl

/-- The actual converted strip of a configuration in the retained stage geometry. -/
def toStrip (input output : mixedStageChord G (P.data s) s)
    (u : (geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output) :
    {v : Floer.Strip (P.data s) input output // v.Nonstationary} :=
  NativeRetainedUnaryGeometry.strip (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E)) none (some s) input output u

/-- The physical representative, energy and original globally labelled integral class agree. -/
theorem readback (input output : mixedStageChord G (P.data s) s)
    (u : (geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output) :
    let v := toStrip G φ P s input output u
    v.val.map = u.val.2.map.comp (UnaryStrip.expandedUnaryStripSlice u.val.1) ∧
    v.val.energy = u.val.2.solution.energy ∧
    (geometry G φ P s).configurationClass ![none, some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output u =
        mixedStagePairClassMap G s v.val.polygonClass ∧
    EqOn (stripMap v.val.map)
      (u.val.2.solution.toFun ∘ UnaryStrip.unaryFullStripChart u.val.1) Floer.closedStrip := by
  dsimp only [toStrip, NativeRetainedUnaryGeometry.strip]
  obtain ⟨hm, he, hc, hp⟩ := unaryConfigurationStrip_readback
    (geometry G φ P s) none (some s) input output (markedStripData G φ P s none (some s)) u
  exact ⟨hm, he, hc.trans (class_transport G φ P s
    (unaryConfigurationStrip (geometry G φ P s) none (some s) input output
      (markedStripData G φ P s none (some s)) u).val).symm, hp⟩

/-- The named homeomorphism reads exactly this representative, with no quotient reselection. -/
theorem quotientHomeomorph_apply (input output : mixedStageChord G (P.data s) s)
    (u : (geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (geometry G φ P s) none (some s) input) output) :
    quotientHomeomorph G φ P s input output
      (moduliPoint (geometry G φ P s) ![none, some s]
        (unaryInputs (geometry G φ P s) none (some s) input) output u) =
      stripPoint (P.data s) input output (toStrip G φ P s input output u) :=
  NativeRetainedUnaryGeometry.quotientHomeomorph_apply (mixedStageLabels G) (P.data s)
    (V4.potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E)) none (some s) input output
    (label_closed G φ none) (label_closed G φ (some s)) u

/-- These same native components meet the published extraction stability input. -/
theorem componentStable :
    UnaryComponentStable (geometry G φ P s) (boundaryStructure (E := E)) :=
  unaryComponentStable_of_markedStripData (markedStripData G φ P s)

end JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
