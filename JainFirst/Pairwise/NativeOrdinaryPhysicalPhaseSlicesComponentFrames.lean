module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesTube
public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationField
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Instance
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.StripDomain

/-! Read the fixed normalized tubes in each original component's own
physical frame. The right comparison is the same retained pair's fixed
parallel transport from output to middle, not a limiting alignment. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.Frames.Transport
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q₀" => ((chordStart,chordStart) : Square)
local notation "q₁" => ((chordFinish,stripTransportMidpoint) : Square)

/-- The actual native model reader at any compactified point of a fixed
rotation transport, with its unchanged product norm. -/
def pointModelRead {D : Type} [Fintype D] {m : C(Square,D → UnitSphere)}
    (T : StripProductTransport m) (q : Square) :
    (D → Plane) ≃ₗᵢ[ℝ] (D → Plane) :=
  { ((T.tangentFromModel q).trans
      (tangentSpaceCastModel (sphereProductModel D) (m q))).toLinearEquiv with
    norm_map' := T.norm_tangentFromModel q }

private theorem transportRaw_eq_ambient {D : Type} [Fintype D] {m : C(Square,D → UnitSphere)}
    (T : StripProductTransport m) (q : Square) (x : D → Plane) (d : D) :
    sphereRawTangent (m q d) (T.tangentFromModel q x d) = ofLp (T.ambientTangentFrame q x d) := by
  change _ = ofLp (mfderiv (sphereProductModel D) 𝓘(ℝ,D → Vec3)
    (sphereProductInclusion D) (m q) (T.tangentFromModel q x) d)
  rw [sphereProductInclusion_mfderiv_apply]
  rfl

theorem pointModelRead_raw {D : Type} [Fintype D] {m : C(Square,D → UnitSphere)}
    (T : StripProductTransport m) (q : Square) (x : D → Plane) (d : D) :
    sphereRawTangent (m q d) (pointModelRead T q x d) =
      ofLp (T.ambientTangentFrame q x d) :=
  transportRaw_eq_ambient T q x d

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane
local notation "Q" z:max => ((stripParameter (z : Point).1,chordParameter (z : Point).2) : Square)
local notation "Uu" => (MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) W.axes)
local notation "Uv" => (MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G v) W.axes)

/-- Both original component ends are the same fixed middle point. -/
theorem component_middle_points : Uu q₁ = middle.val chordStart ∧ Uv q₀ = middle.val chordStart :=
  ⟨straightened_finish G u W.axes W.hamiltonian_eq _,
    straightened_start G v W.axes W.hamiltonian_eq _⟩

/-- Fixed physical parallel transport from the original output-frame
model to the middle-frame model of the right component. -/
def rightComponentBridge : Fibre ≃ₗᵢ[ℝ] Fibre :=
  (cornerTwist W.left).trans (pointModelRead W.left q₁)

def leftComponentCoordinate : Fibre ≃ₗᵢ[ℝ] Fibre := cornerTwist W.left

def rightComponentCoordinate : Fibre ≃ₗᵢ[ℝ] Fibre :=
  (rightComponentBridge W).trans (cornerTwist W.right)

/-- The fixed physical tangent read by the right component is exactly
the retained end rotation of the output-anchor tangent. -/
theorem rightComponentBridge_raw (x : Fibre) (d : Dart E) :
    sphereRawTangent (Uv q₀ d) (rightComponentBridge W x d) =
      ((W.left.coords d).matrix q₁ * ((W.left.coords d).matrix q₀)ᵀ) *ᵥ
        sphereRawTangent (output.val chordStart d) (x d) := by
  have hm := component_middle_points W
  rw [show Uv q₀ = Uu q₁ from hm.2.trans hm.1.symm]
  change sphereRawTangent (Uu q₁ d) (pointModelRead W.left q₁ (cornerTwist W.left x) d) = _
  rw [pointModelRead_raw,ambientTangentFrame_cornerTwist_apply]
  have hout : Uu q₀ = output.val chordStart := by
    rw [MixedStageCompatibleCoreMap.straightened_apply]
    change chordFlow (mixedStageRoundData W.axes) 0 0 (u.map q₀) = _
    rw [chordFlow_self]
    exact u.atOutput chordStart
  rw [hout,Matrix.mulVec_mulVec]
  rfl

/-- The normalized fixed left physical tube is the original component
formula after one fixed real isometry of its native fibre. -/
theorem leftTube_component (w : Point) (x : Fibre) :
    leftTube W (w,x) = mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G u) W.left (Q w,leftComponentCoordinate W x) := by
  have hd : leftDirection W w x = mixedStageCompatibleCoreSpatialDirection G W.axes
      (MixedStageCompatibleCoreMap.ofStrip G u) (W.left.matrixMap (Q w)) (cornerTwist W.left x) := by
    funext d
    rw [mixedStageCompatibleCoreSpatialDirection_eq_native,dartRawTangent,
      transportRaw_eq_ambient,ambientTangentFrame_cornerTwist_apply]
    have hout : Uu q₀ = output.val chordStart := by
      rw [MixedStageCompatibleCoreMap.straightened_apply]
      change chordFlow (mixedStageRoundData W.axes) 0 0 (u.map q₀) = _
      rw [chordFlow_self]
      exact u.atOutput chordStart
    rw [hout,Matrix.mulVec_mulVec]
    rfl
  simp only [leftTube,hd,mixedStageCompatibleCoreSpatialCompactTube,leftComponentCoordinate,stripMap]

/-- The right phase retains the actual parallel-transport bridge between
the two original components; it is not the independent corner model of v. -/
theorem rightTube_component (w : Point) (x : Fibre) :
    rightTube W (w,x) = mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G v) W.right (Q w,rightComponentCoordinate W x) := by
  have hstart (d : Dart E) : (W.right.coords d).matrix q₀ =
      (W.right.coords d).matrix (chordStart,stripTransportMidpoint) :=
    matrix_start_eq (W.right.coords d) (fun t ↦ congrFun
      (straightened_start G v W.axes W.hamiltonian_eq t) d) chordStart
  have hd : rightDirection W w x = mixedStageCompatibleCoreSpatialDirection G W.axes
      (MixedStageCompatibleCoreMap.ofStrip G v) (W.right.matrixMap (Q w))
        (cornerTwist W.right (rightComponentBridge W x)) := by
    funext d
    rw [mixedStageCompatibleCoreSpatialDirection_eq_native,dartRawTangent,
      transportRaw_eq_ambient,ambientTangentFrame_cornerTwist_apply,rightComponentBridge_raw]
    change _ = (W.right.coords d).matrix (Q w) *ᵥ (((W.right.coords d).matrix q₀)ᵀ *ᵥ _)
    rw [hstart]
    simp only [rightDirection,Matrix.mulVec_mulVec,Matrix.mul_assoc,stripMap]
  simp only [rightTube,hd,mixedStageCompatibleCoreSpatialCompactTube,rightComponentCoordinate,
    LinearIsometryEquiv.trans_apply,stripMap]

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.rightTube_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.rightTube_component
