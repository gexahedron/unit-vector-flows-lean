module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
public import JainFirst.Floer.RoundDiscProductEquatorRealChart
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductEquatorRealChart
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.BlockF2Branes

/-! The true product of the three circle Cayley phase charts, expressed in
the actual lower Clifford support and its pointed marked representatives. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Native.Slice.Block

local notation "R" => (Fin 3 → ℝ)
local notation "C" => (Fin 3 → Circle)
local notation "T" => cliffordTorus (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "a(" p ")" => roundTorusMovingHemisphereDiscPointCoordinates p
local notation "θ" => roundTorusMovingHemisphereDiscMarkedPhase

private theorem roundTorusMovingHemisphereDiscEquatorPoint_injective :
    Injective roundDiscSphereEquatorPoint := by
  intro b c h
  apply Subtype.ext
  apply OnePoint.coe_injective
  exact TiltedTorus.sphereCoordinates.injective (congrArg Subtype.val h)

private def roundTorusMovingHemisphereDiscCircleSatHomeomorph : Circle ≃ₜ roundDiscSphereEquator :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective roundDiscSphereEquatorPoint
      ⟨roundTorusMovingHemisphereDiscEquatorPoint_injective, surjective_roundDiscSphereEquatorPoint⟩)
    continuous_roundDiscSphereEquatorPoint

/-- The actual real phase curve, as a circle-valued open chart. -/
def roundTorusMovingHemisphereDiscCirclePhaseChart (a : Circle) : OpenPartialHomeomorph ℝ Circle :=
  (roundDiscEquatorRealChart a).trans roundTorusMovingHemisphereDiscCircleSatHomeomorph.symm.toOpenPartialHomeomorph

theorem roundTorusMovingHemisphereDiscCirclePhaseChart_apply (a : Circle) (r : ℝ) :
    roundTorusMovingHemisphereDiscCirclePhaseChart a r = roundDiscEquatorCircleCurve a r := by
  let e := roundTorusMovingHemisphereDiscCircleSatHomeomorph
  apply e.injective
  change e (e.symm (roundDiscEquatorRealChart a r)) = _
  rw [e.apply_symm_apply]
  apply Subtype.ext
  exact (roundDiscEquatorCircleCurve_embed a r).symm

theorem roundTorusMovingHemisphereDiscCirclePhaseChart_source (a : Circle) :
    (roundTorusMovingHemisphereDiscCirclePhaseChart a).source = univ := by
  unfold roundTorusMovingHemisphereDiscCirclePhaseChart
  simp [roundDiscEquatorRealChart]

def roundTorusMovingHemisphereDiscLowerPoint (z : C) : T :=
  ⟨(B).embedding z, roundTorusMovingHemisphereDiscLower_support ▸ mem_range_self z⟩

private theorem roundTorusMovingHemisphereDiscLowerPoint_read (p : T) :
    roundTorusMovingHemisphereDiscLowerPoint a(p) = p := by
  apply Subtype.ext
  funext i
  change (B).embedding a(p) i = p.val i
  rw [roundTorusMovingHemisphereDiscLower_embedding_apply]
  change TiltedTorus.sphereCoordinates ((a(p) i : ℂ) : OnePoint ℂ) = _
  rw [show TiltedTorus.sphereCoordinates ((a(p) i : ℂ) : OnePoint ℂ) =
    OnePoint.homeomorphSphere ((a(p) i : ℂ) : OnePoint ℂ) from roundRiemannSphere_apply _]
  exact Torus.pointCoordinates_apply p i

private theorem roundTorusMovingHemisphereDiscLowerPoint_injective :
    Injective roundTorusMovingHemisphereDiscLowerPoint := by
  intro x y he
  funext i
  apply roundTorusMovingHemisphereDiscEquatorPoint_injective
  apply Subtype.ext
  have H := congrFun (congrArg Subtype.val he) i
  change (B).embedding x i = (B).embedding y i at H
  rwa [roundTorusMovingHemisphereDiscLower_embedding_apply,
    roundTorusMovingHemisphereDiscLower_embedding_apply] at H

/-- The literal lower brane map as a homeomorphism onto its given support. -/
def roundTorusMovingHemisphereDiscLowerHomeomorph : C ≃ₜ T where
  toFun := roundTorusMovingHemisphereDiscLowerPoint
  invFun := roundTorusMovingHemisphereDiscPointCoordinates
  left_inv z := roundTorusMovingHemisphereDiscLowerPoint_injective
    (roundTorusMovingHemisphereDiscLowerPoint_read (roundTorusMovingHemisphereDiscLowerPoint z))
  right_inv := roundTorusMovingHemisphereDiscLowerPoint_read
  continuous_toFun := (contMDiff_lowerParam (0 : ℝ)).continuous.subtype_mk _
  continuous_invFun := continuous_roundTorusMovingHemisphereDiscPointCoordinates

/-- Open actual phase chart from the three real Cayley parameters. -/
def roundTorusMovingHemisphereDiscPhaseChart (b : C) : OpenPartialHomeomorph R T :=
  (OpenPartialHomeomorph.pi (fun i ↦ roundTorusMovingHemisphereDiscCirclePhaseChart (b i))).trans
    roundTorusMovingHemisphereDiscLowerHomeomorph.toOpenPartialHomeomorph

theorem roundTorusMovingHemisphereDiscPhaseChart_apply (b : C) (r : R) :
    roundTorusMovingHemisphereDiscPhaseChart b r = roundTorusMovingHemisphereDiscLowerPoint (θ b r) := by
  change roundTorusMovingHemisphereDiscLowerPoint
    (fun i ↦ roundTorusMovingHemisphereDiscCirclePhaseChart (b i) (r i)) = _
  congr 1
  funext i
  exact roundTorusMovingHemisphereDiscCirclePhaseChart_apply (b i) (r i)

theorem roundTorusMovingHemisphereDiscPhaseChart_source (b : C) :
    (roundTorusMovingHemisphereDiscPhaseChart b).source = univ := by
  unfold roundTorusMovingHemisphereDiscPhaseChart
  simp [PartialEquiv.pi_source, roundTorusMovingHemisphereDiscCirclePhaseChart_source]

theorem roundTorusMovingHemisphereDiscPhaseChart_zero (p : T) :
    roundTorusMovingHemisphereDiscPhaseChart a(p) 0 = p := by
  rw [roundTorusMovingHemisphereDiscPhaseChart_apply, roundTorusMovingHemisphereDiscMarkedPhase_zero,
    roundTorusMovingHemisphereDiscLowerPoint_read]

theorem roundTorusMovingHemisphereDiscPhaseChart_coordinates (a : C) (r : R) :
    roundTorusMovingHemisphereDiscPointCoordinates (roundTorusMovingHemisphereDiscPhaseChart a r) = θ a r := by
  rw [roundTorusMovingHemisphereDiscPhaseChart_apply]
  exact roundTorusMovingHemisphereDiscLowerHomeomorph.symm_apply_apply (θ a r)

end JainFirst.NativeInterface.V2
