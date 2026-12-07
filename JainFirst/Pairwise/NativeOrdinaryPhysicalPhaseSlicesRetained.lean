module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesTube
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-! Read back the fixed exterior maps through the exact coefficient tube
selected by the original retained family. The individual radii are not
silently replaced by their common lower bound. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)

/-- The exact restored tube, including its whole original displacement
region, is the finite physical formula used by the plateau calculations. -/
theorem restoredTube_twisted (R : NeckRay W) (z : Point) (x : Fibre) :
    (W.restored R.val R.property).coefficientSection.tube.tube
      (z,cornerTwist (T R) x) = normalizedNeckTube W R (z,x) := by
  let B := W.restored R.val R.property
  let c := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  let c' := neckCore W R
  have hm : c = c' := compatibleCore_eq_of_map_eq (W.restored_map R.val R.property)
  have ha : B.auxiliaryAxes = W.axes := (W.restored_framed R.val R.property).1
  have hT : ∀ d : Dart E, ∀ q : Square,
      (B.transport.coords d).matrix q = ((T R).coords d).matrix q :=
    W.restored_transport R.val R.property
  rw [← B.coefficientSection.tube.compactTube_pullback,
    B.coefficientSection.compactTube_eq]
  suffices h : ∀ (m n : MixedStageCompatibleCoreMap G s) (a b : Dart E → Vec3)
      (L : StripProductTransport (m.straightened a))
      (K : StripProductTransport (n.straightened b)),
      m = n → a = b → (∀ d q, (L.coords d).matrix q = (K.coords d).matrix q) →
      ∀ q y, mixedStageCompatibleCoreSpatialCompactTube G φ a m L (q,y) =
        mixedStageCompatibleCoreSpatialCompactTube G φ b n K (q,y) by
    exact h c c' B.auxiliaryAxes W.axes B.transport (T R) hm ha hT _ _
  intro m n a b L K hmn hab hmatrix q y
  subst n
  subst b
  cases productTransport_eq_of_pointwise_matrix_eq hmatrix
  rfl

/-- Left plateau on every displacement in the exact original chart. -/
theorem restoredTube_left (R : NeckRay W) (w : Point)
    (hw : w ∈ Floer.closedStrip) (hleft : w.1-R.val ≤ -1) (x : Fibre) :
    (W.restored R.val R.property).coefficientSection.tube.tube
      (w-(R.val,0),cornerTwist (T R) x) = leftTube W (w,x) := by
  rw [restoredTube_twisted W R]
  exact normalizedNeckTube_left W R w hw hleft x

/-- Right plateau on every displacement in the exact original chart. -/
theorem restoredTube_right (R : NeckRay W) (w : Point)
    (hw : w ∈ Floer.closedStrip) (hright : 1 ≤ w.1+R.val) (x : Fibre) :
    (W.restored R.val R.property).coefficientSection.tube.tube
      (w-(-R.val,0),cornerTwist (T R) x) = rightTube W (w,x) := by
  rw [restoredTube_twisted W R]
  exact normalizedNeckTube_right W R w hw hright x

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restoredTube_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restoredTube_right
