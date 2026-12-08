module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
public import JainFirst.Pairwise.TrineGlobalEmbeddings
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClass

/-!
# The native unary realization of the same selected local height datum

The two labels are exactly the original trine and equator supports. The
construction retains `F.data aL`, its full chord paths and its full signed
integral classes. Both actual frozen boundary structures and the native
determinant Maslov functions are named explicitly; no new local packet is
selected.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

open Floer _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

local notation "L" => stripLabels globalTrine globalEquators

/-- One geometry on the exact retained local height datum and its original two labels. -/
def geometry : NativeInterface.Geometry (form := trineProductForm) L :=
  NativeRetainedUnaryGeometry.geometry L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible

@[simp] theorem pairData : (geometry F aL).pairData false true = F.data aL := rfl

/-- The marked unary equations and expansions are the literal strip ones. -/
theorem markedStripData : UnaryMarkedStripData (geometry F aL) :=
  NativeRetainedUnaryGeometry.markedStripData L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible

/-- Closedness is inherited from the actual compact trine and equator embeddings. -/
theorem label_closed (side : Bool) : IsClosed (L side) := by
  cases side with
  | false => exact isCompact_globalTrine.isClosed
  | true => exact isCompact_globalEquators.isClosed

/-- The original quotient topology of the same local datum and complete chord paths. -/
def quotientHomeomorph
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators) :
    (geometry F aL).Moduli ![false, true]
      (unaryInputs (geometry F aL) false true input) output ≃ₜ StripModuli input output :=
  NativeRetainedUnaryGeometry.quotientHomeomorph L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible false true input output
    (label_closed false) (label_closed true)

/-- The full published native realization contract, for the retained local datum itself. -/
theorem realization : UnaryStripRealization (geometry F aL) false true :=
  NativeRetainedUnaryGeometry.realization L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible false true
    (label_closed false) (label_closed true)

/-- The actual round structure frozen on both physical boundary branes. -/
def boundaryStructure (_side : Bool) :
    SmoothAlmostComplexStructure triangleModel TrineProduct := triangleProductStructure

theorem lower_structure (x : TrineProduct) :
    (F.data aL).complexStructure.tangentEndomorphism (0, x) =
      (boundaryStructure false).toEndomorphism x :=
  F.roundBoundary aL false x

theorem upper_structure (x : TrineProduct) :
    (F.data aL).complexStructure.tangentEndomorphism (1, x) =
      (boundaryStructure true).toEndomorphism x :=
  F.roundBoundary aL true x

private theorem label_eq_nativeBoundary (side : Bool) :
    L side = (if side then globalEquators else globalTrine) := by
  cases side <;> rfl

/-- The original determinant Maslov function, with its original physical side label.
The equality transport only identifies the two Boolean presentations of that label. -/
def boundaryMaslov (side : Bool) (B : DiscClass (L side)) : ℤ :=
  trineNativeBoundaryMaslov side
    (Eq.mp (congrArg (fun A : Set TrineProduct ↦ DiscClass A)
      (label_eq_nativeBoundary side)) B)

theorem boundaryMaslov_actual (side : Bool) (B : DiscClass (L side)) :
    boundaryMaslov side B = trineNativeBoundaryMaslov side
      (Eq.mp (congrArg (fun A : Set TrineProduct ↦ DiscClass A)
        (label_eq_nativeBoundary side)) B) := rfl

/-- The native trine restriction is the original relative Maslov homomorphism. -/
theorem lower_maslov (B : DiscClass globalTrine) :
    boundaryMaslov false B = trineRelativeMaslov B :=
  trineNativeBoundaryMaslov_trine B

/-- The original two-label class is literally the native geometry's strip class. -/
theorem class_transport
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    (v : Floer.Strip (F.data aL) input output) :
    v.polygonClass = stripClassWithLabels (geometry F aL) false true v := by
  rw [v.polygonClass_eq_signedSquareClass, ← signedSquareClass_eq_stripClassWithLabels]

/-- The actual strip read from a configuration of the fixed local geometry. -/
def toStrip (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : (geometry F aL).Configurations ![false, true]
      (unaryInputs (geometry F aL) false true input) output) :
    {v : Floer.Strip (F.data aL) input output // v.Nonstationary} :=
  NativeRetainedUnaryGeometry.strip L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible false true input output u

/-- Physical maps, energy and the full original integral class are retained together. -/
theorem readback (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : (geometry F aL).Configurations ![false, true]
      (unaryInputs (geometry F aL) false true input) output) :
    let v := toStrip F aL input output u
    v.val.map = u.val.2.map.comp (UnaryStrip.expandedUnaryStripSlice u.val.1) ∧
    v.val.energy = u.val.2.solution.energy ∧
    (geometry F aL).configurationClass ![false, true]
      (unaryInputs (geometry F aL) false true input) output u = v.val.polygonClass ∧
    EqOn (stripMap v.val.map)
      (u.val.2.solution.toFun ∘ UnaryStrip.unaryFullStripChart u.val.1) Floer.closedStrip := by
  dsimp only [toStrip, NativeRetainedUnaryGeometry.strip]
  obtain ⟨hm, he, hc, hp⟩ := unaryConfigurationStrip_readback
    (geometry F aL) false true input output (markedStripData F aL false true) u
  exact ⟨hm, he, hc.trans (class_transport F aL
    (unaryConfigurationStrip (geometry F aL) false true input output
      (markedStripData F aL false true) u).val).symm, hp⟩

/-- The named homeomorphism sends the configuration to this same readback strip. -/
theorem quotientHomeomorph_apply
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (u : (geometry F aL).Configurations ![false, true]
      (unaryInputs (geometry F aL) false true input) output) :
    quotientHomeomorph F aL input output
      (moduliPoint (geometry F aL) ![false, true]
        (unaryInputs (geometry F aL) false true input) output u) =
      stripPoint (F.data aL) input output (toStrip F aL input output u) :=
  NativeRetainedUnaryGeometry.quotientHomeomorph_apply L (F.data aL)
    triangleProductStructure triangleProductStructure_compatible false true input output
    (label_closed false) (label_closed true) u

/-- The same native realization supplies the extraction stability input. -/
theorem componentStable : UnaryComponentStable (geometry F aL) boundaryStructure :=
  unaryComponentStable_of_markedStripData (markedStripData F aL)

end JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
