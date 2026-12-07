module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesMatrices
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-! Literal whole-fibre exterior equality after the published corner twist.
There is no displacement restriction in these formulas; admitted balls
are retained later only to construct the compatible physical inverse. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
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
set_option synthInstance.maxHeartbeats 180000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q₀" => ((chordStart,chordStart) : Square)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane

local instance phaseTubeManifold : IsManifold (sphereProductModel (Dart E)) ∞
    (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "Q" z:max => ((stripParameter (z : Point).1,chordParameter (z : Point).2) : Square)

/-- The actual smooth physical fibre map, written after exactly the
constant twist already selected for the ordinary-stage source. -/
def normalizedNeckTube (R : NeckRay W) (p : Point × Fibre) : Dart E → UnitSphere :=
  mixedStageCompatibleCoreSpatialCompactTube G φ W.axes (neckCore W R) (T R)
    (Q p.1,cornerTwist (T R) p.2)

def leftDirection (w : Point) (x : Fibre) : Dart E → Fin 3 → ℝ :=
  fun d ↦ (stripMap (W.left.coords d).matrix w * ((W.left.coords d).matrix q₀)ᵀ) *ᵥ
    sphereRawTangent (output.val chordStart d) (x d)

def rightDirection (w : Point) (x : Fibre) : Dart E → Fin 3 → ℝ :=
  fun d ↦ (stripMap (W.right.coords d).matrix w *
    ((W.right.coords d).matrix (chordStart,stripTransportMidpoint))ᵀ *
    (W.left.coords d).matrix (chordFinish,stripTransportMidpoint) *
    ((W.left.coords d).matrix q₀)ᵀ) *ᵥ sphereRawTangent (output.val chordStart d) (x d)

/-- One fixed physical component tube. The incoming/outgoing strips and
all native time variables are the original ones. -/
def leftTube (p : Point × Fibre) : Dart E → UnitSphere :=
  mixedStageRawTube G φ W.axes (chordParameter p.1.2)
    (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened W.axes) p.1)
    (leftDirection W p.1 p.2)

def rightTube (p : Point × Fibre) : Dart E → UnitSphere :=
  mixedStageRawTube G φ W.axes (chordParameter p.1.2)
    (stripMap ((MixedStageCompatibleCoreMap.ofStrip G v).straightened W.axes) p.1)
    (rightDirection W p.1 p.2)

/-- Read the original finite direction through the actual given frame.
This equality is for every fibre vector, not only a solution or tangent. -/
theorem normalizedNeckDirection (R : NeckRay W) (q : Square) (x : Fibre) (d : Dart E) :
    mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R)
      ((T R).matrixMap q) (cornerTwist (T R) x) d =
      (((T R).matrixMap q d * ((T R).matrixMap q₀ d)ᵀ) *ᵥ
        sphereRawTangent (output.val chordStart d) (x d)) := by
  rw [mixedStageCompatibleCoreSpatialDirection_eq_native]
  have hread : ofLp ((T R).ambientTangentFrame q (cornerTwist (T R) x) d) =
      dartRawTangent ((neckCore W R).straightened W.axes q)
        ((T R).tangentFromModel q (cornerTwist (T R) x)) d := by
    change ofLp (mfderiv (sphereProductModel (Dart E)) 𝓘(ℝ,Dart E → Vec3)
      (sphereProductInclusion (Dart E)) ((neckCore W R).straightened W.axes q)
      ((T R).tangentFromModel q (cornerTwist (T R) x)) d) = _
    rw [sphereProductInclusion_mfderiv_apply]
    rfl
  rw [← hread,ambientTangentFrame_cornerTwist_apply,neckCore_straightened_corner W R,
    Matrix.mulVec_mulVec]

/-- The original physical left tube is independent of neck after twist,
on its literal translated exterior band and for every displacement. -/
theorem normalizedNeckTube_left (R : NeckRay W) (w : Point)
    (hw : w ∈ Floer.closedStrip) (hleft : w.1-R.val ≤ -1) (x : Fibre) :
    normalizedNeckTube W R (w-(R.val,0),x) = leftTube W (w,x) := by
  let z : Point := w-(R.val,0)
  have htime : z.2 = w.2 := by simp only [z,Prod.snd_sub,sub_zero]
  have hz : z ∈ Floer.closedStrip := by
    change z.2 ∈ Icc (0 : ℝ) 1
    rw [htime]
    exact hw
  have hzleft : z.1 ≤ -1 := hleft
  have hcentre : stripMap ((neckCore W R).straightened W.axes) z =
      stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened W.axes) w := by
    change chordFlow (mixedStageRoundData W.axes) (chordParameter z.2 : ℝ) 0
      (stripMap (W.frames.map R.val) z) =
        chordFlow (mixedStageRoundData W.axes) (chordParameter w.2 : ℝ) 0 (stripMap u.map w)
    have he := ((W.frames.construction R.val R.property).physical G φ P).2.2.2.2.2.1 z hz hzleft
    have hshift : z+(R.val,0) = w := sub_add_cancel _ _
    rw [he,hshift,htime]
  have hdir : mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R)
      ((T R).matrixMap (Q z)) (cornerTwist (T R) x) = leftDirection W w x := by
    funext d
    rw [normalizedNeckDirection W R (Q z) x d]
    change (stripMap ((T R).coords d).matrix z * (((T R).coords d).matrix q₀)ᵀ) *ᵥ _ = _
    rw [normalized_transport_left W R d z hz hzleft]
    have he : (z.1+R.val,z.2) = w := by dsimp [z]; ext <;> simp
    rw [he]
    rfl
  change mixedStageRawTube G φ W.axes (chordParameter z.2)
    (stripMap ((neckCore W R).straightened W.axes) z) _ = _
  rw [hcentre,hdir,htime,leftTube]

/-- The fixed right tube has the exact two middle-end matrices from the
retained family; its identity likewise holds on the whole fibre. -/
theorem normalizedNeckTube_right (R : NeckRay W) (w : Point)
    (hw : w ∈ Floer.closedStrip) (hright : 1 ≤ w.1+R.val) (x : Fibre) :
    normalizedNeckTube W R (w-(-R.val,0),x) = rightTube W (w,x) := by
  let z : Point := w-(-R.val,0)
  have htime : z.2 = w.2 := by simp only [z,Prod.snd_sub,sub_zero]
  have hz : z ∈ Floer.closedStrip := by
    change z.2 ∈ Icc (0 : ℝ) 1
    rw [htime]
    exact hw
  have hzright : 1 ≤ z.1 := by simpa only [z,Prod.fst_sub,sub_neg_eq_add] using hright
  have hcentre : stripMap ((neckCore W R).straightened W.axes) z =
      stripMap ((MixedStageCompatibleCoreMap.ofStrip G v).straightened W.axes) w := by
    change chordFlow (mixedStageRoundData W.axes) (chordParameter z.2 : ℝ) 0
      (stripMap (W.frames.map R.val) z) =
        chordFlow (mixedStageRoundData W.axes) (chordParameter w.2 : ℝ) 0 (stripMap v.map w)
    have he := ((W.frames.construction R.val R.property).physical G φ P).2.2.2.2.2.2.1 z hz hzright
    have hshift : z-(R.val,0) = w := by dsimp [z]; ext <;> simp
    rw [he,hshift,htime]
  have hdir : mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R)
      ((T R).matrixMap (Q z)) (cornerTwist (T R) x) = rightDirection W w x := by
    funext d
    rw [normalizedNeckDirection W R (Q z) x d]
    change (stripMap ((T R).coords d).matrix z * (((T R).coords d).matrix q₀)ᵀ) *ᵥ _ = _
    rw [normalized_transport_right W R d z hz hzright]
    have he : (z.1-R.val,z.2) = w := by dsimp [z]; ext <;> simp
    rw [he]
    rfl
  change mixedStageRawTube G φ W.axes (chordParameter z.2)
    (stripMap ((neckCore W R).straightened W.axes) z) _ = _
  rw [hcentre,hdir,htime,rightTube]

/-- The fixed physical component maps have exactly the original centres. -/
theorem leftTube_zero (w : Point) : leftTube W (w,0) = stripMap u.map w := by
  have hd : leftDirection W w 0 = 0 := by
    funext d
    simp [leftDirection,sphereRawTangent]
  rw [leftTube,hd,mixedStageRawTube_zero]
  change chordFlow (mixedStageRoundData W.axes) 0 (chordParameter w.2)
    (chordFlow (mixedStageRoundData W.axes) (chordParameter w.2) 0 (stripMap u.map w)) = _
  rw [chordFlow_trans _ (SmoothTwoForm.IsSymplectic.isNondegenerate
    (sphereProductForm_isSymplectic (Dart E))),chordFlow_self]

theorem rightTube_zero (w : Point) : rightTube W (w,0) = stripMap v.map w := by
  have hd : rightDirection W w 0 = 0 := by
    funext d
    simp [rightDirection,sphereRawTangent]
  rw [rightTube,hd,mixedStageRawTube_zero]
  change chordFlow (mixedStageRoundData W.axes) 0 (chordParameter w.2)
    (chordFlow (mixedStageRoundData W.axes) (chordParameter w.2) 0 (stripMap v.map w)) = _
  rw [chordFlow_trans _ (SmoothTwoForm.IsSymplectic.isNondegenerate
    (sphereProductForm_isSymplectic (Dart E))),chordFlow_self]

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.normalizedNeckTube_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.normalizedNeckTube_right
