module

public import JainFirst.Unconditional.DiscScaleFrames.CompactCoordinate
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleFeatures
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
import all JainFirst.Native.SliceStationaryStrips
import all Mathlib.Basic.Real.Basic

/-!
# Continuity of the literal retained local-S tube

The fixed original lift is evaluated on the uniquely determined compactified
insertion coordinate. Its full compact-square readback follows by density
from the published finite-strip readback. The original common midpoint
then gives one finite-dimensional ambient formula for every positive scale.
This proves continuity of W's actual compact tube, including both full ends.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Pos" => Ioi (0 : ℝ)
local notation "mid" => (stripTransportMidpoint,stripTransportMidpoint)

section ActualTransport

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b) (node : ℝ)

/-- Compact-square features of the already retained original lift. -/
def compactTrineFeatures (p : Pos × Square) : TrineSpatialFeatures :=
  nativeTrineFeatureReadout (x.val chordStart)
    (p.2.2, fun i ↦ R.fixedLift i (p.2.2,compactDiscCoordinate side node p.1 p.2))

theorem continuous_compactTrineFeatures : Continuous (compactTrineFeatures R node) := by
  have ht : Continuous (fun p : Pos × Square ↦ (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hi := ht.prodMk (continuous_compactDiscCoordinate side node)
  have hr (i : Fin 3) : Continuous (fun p : Pos × Square ↦
      R.fixedLift i (p.2.2,compactDiscCoordinate side node p.1 p.2)) :=
    (R.fixedLift_smooth i).continuousOn.comp_continuous hi
      (fun p ↦ ⟨p.2.2.property,compactDiscCoordinate_mem side node p.1 p.2⟩)
  exact (nativeTrineFeatureReadout (x.val chordStart)).continuous.comp
    (ht.prodMk (continuous_pi hr))

/-- The compact features coincide with the original retained matrices and
positions everywhere, including the two compactified chord faces. -/
theorem compactTrineFeatures_eq_actual (hεL : 0 < εL) (hπ : εL < Real.pi)
    (ε : Pos) (q : Square) :
    compactTrineFeatures R node (ε,q) =
      trineSpatialFeatures (TrineFace.preglue b node ε.property)
        (R.transport node ε.val ε.property) q := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have hc : Continuous (fun q : Square ↦ compactTrineFeatures R node (ε,q)) :=
    (continuous_compactTrineFeatures R node).comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (trineSpatialFeatures (TrineFace.preglue b node ε.property)
      (R.transport node ε.val ε.property)) :=
    (trineSpatialFeatures (TrineFace.preglue b node ε.property)
      (R.transport node ε.val ε.property)).continuous
  have hEq : (fun q : Square ↦ compactTrineFeatures R node (ε,q)) =
      (trineSpatialFeatures (TrineFace.preglue b node ε.property)
        (R.transport node ε.val ε.property) : Square → TrineSpatialFeatures) := by
    apply he.equalizer hc hr
    funext p
    obtain ⟨s,t⟩ := p
    change compactTrineFeatures R node (ε,(stripParameter s,t)) =
      (trineSpatialFeatures (TrineFace.preglue b node ε.property)
        (R.transport node ε.val ε.property)) (stripParameter s,t)
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have h := jointPositiveScaleTrineFeatures_eq_actual R node hεL hπ
      ε.val ε.property (s,(t : ℝ)) t.property
    simpa only [compactTrineFeatures,compactDiscCoordinate_finite,
      jointPositiveScaleTrineFeatures,trineSpatialResidualFeatureMap,ht] using h
  exact congrFun hEq q

/-- The same native compact tube is continuous jointly in positive scale,
the full compactified strip position, and the original fibre vector. -/
theorem continuous_actualTrineCompactTube (hεL : 0 < εL) (hπ : εL < Real.pi) :
    Continuous (fun p : Pos × (Square × TrineArcFibre) ↦
      trineSpatialCompactTube (TrineFace.preglue b node p.1.property)
        (R.transport node p.1.val p.1.property) p.2) := by
  let f₀ := TrineFace.preglue b node (show (0 : ℝ) < 1 from zero_lt_one)
  let A (p : Pos × (Square × TrineArcFibre)) :=
    trineSpatialResidualAmbient f₀ (compactTrineFeatures R node (p.1,p.2.1),p.2.2)
  have hc : Continuous A :=
    (contDiff_trineSpatialResidualAmbient f₀).continuous.comp
      (((continuous_compactTrineFeatures R node).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
  have hRead (p : Pos × (Square × TrineArcFibre)) : A p =
      trineSpatialInclusion (trineSpatialCompactTube
        (TrineFace.preglue b node p.1.property)
        (R.transport node p.1.val p.1.property) p.2) := by
    let f := TrineFace.preglue b node p.1.property
    have hm : f mid = f₀ mid :=
      (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b node p.1.property).trans
        (TrineFace.preglue_spatial_midpoint_eq_original_chord hεL hπ b node
          (show (0 : ℝ) < 1 from zero_lt_one)).symm
    have ha : trineSpatialResidualAmbient f = trineSpatialResidualAmbient f₀ := by
      funext z
      unfold trineSpatialResidualAmbient
      rw [trineSpatialAmbientFeature_eq_of_midpoint f f₀ hm]
    dsimp only [A]
    rw [← ha,compactTrineFeatures_eq_actual R node hεL hπ]
    exact trineSpatialResidualAmbient_eq_compactTube f
      (R.transport node p.1.val p.1.property) p.2.1 p.2.2
  have hIn : ∀ p : Pos × (Square × TrineArcFibre),
      A p ∈ sphereProductAmbientOpen (Fin 3) := by
    intro p
    rw [hRead]
    exact trineSpatialInclusion_mem_ambientOpen _
  have hn := contMDiffOn_trineSpatialNormalize.continuousOn.comp_continuous hc hIn
  exact hn.congr (fun p ↦ by
    change trineSpatialNormalize (A p) = _
    rw [hRead,trineSpatialNormalize_inclusion])

end ActualTransport

section RetainedFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- Direct attachment to the exact local-S rows of W: no tube is selected
again after the scale changes. -/
theorem continuous_retainedTrineCompactTube (W : RetainedJointOriginalDiscW P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ) :
    Continuous (fun p : Pos × (Square × TrineArcFibre) ↦
      (W.trineMeasured x side b node p.1.val p.1.property).native.tube.compactTube p.2) := by
  have h := continuous_actualTrineCompactTube (W.trineFrames x side b) node hεL hπ
  exact h.congr (fun p ↦ congrFun
    (W.trine x side b node p.1.val p.1.property).property.2.2.1.symm p.2)

end RetainedFamily

end JainFirst.Unconditional.DiscScaleFrames
