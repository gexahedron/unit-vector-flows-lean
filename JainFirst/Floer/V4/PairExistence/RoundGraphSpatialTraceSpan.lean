module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-!
# Smooth finite spans of the actual graph trace planes

Evaluate a constant basis of compatible axes at the physical boundary
point, and read these actual velocities through the same Gram inverse
that defines the native moving frame.
-/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2650000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "F" => roundGraphSpatialAmbient G φ u
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u
local notation "dι" => (mfderiv Iₛ Iₐ (sphereProductInclusion D))
local notation "point" => roundGraphSpatialEdgePoint G φ u
local notation "frame" => roundGraphSpatialEdgeFrame G φ u T
local notation "planes" => roundGraphSpatialPlanes G φ u T

/-- The physical transverse coordinate of a strip edge. -/
@[expose] def roundGraphSpatialTraceTime (side : Bool) : ℝ := if side then 1 else 0

private theorem sideCoord (side : Bool) (s : ℝ) :
    (stripParameter s, chordParameter (roundGraphSpatialTraceTime side)) =
      (stripParameter s, if side then chordFinish else chordStart) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    cases side
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))

private theorem roundGraphSpatialEdgePoint_eq_section (side : Bool) (s : ℝ) :
    point side s = u.map (stripParameter s, if side then chordFinish else chordStart) := by
  cases side
  · have h := heightGraphStripStraightenedMap_forward G X Y φ u (stripParameter s, chordStart)
    change chordFlow (roundGraphHeightPairData G φ X Y) 0 0
      (heightGraphStripStraightenedMap G X Y φ u (stripParameter s, chordStart)) = _ at h
    rw [chordFlow_self] at h
    exact h
  · have h := heightGraphStripStraightenedMap_forward G X Y φ u (stripParameter s, chordFinish)
    change chordFlow (roundGraphHeightPairData G φ X Y) 0 1
      (heightGraphStripStraightenedMap G X Y φ u (stripParameter s, chordFinish)) = _ at h
    rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y] at h
    exact h

private theorem roundGraphSpatialEdgeFeature_eq_inclusion (side : Bool) (s : ℝ) :
    F (χ (s, roundGraphSpatialTraceTime side), 0) = sphereProductInclusion D (point side s) := by
  let q : Square := (stripParameter s, chordParameter (roundGraphSpatialTraceTime side))
  have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T q) 0
  change F (χ (s, roundGraphSpatialTraceTime side), 0) =
    sphereProductInclusion D (roundGraphSpatialCompactTube G φ u T (q, 0)) at h
  rw [roundGraphSpatialCompactTube_zero, show q = _ from sideCoord side s,
    ← roundGraphSpatialEdgePoint_eq_section G φ u side s] at h
  exact h

private theorem roundGraphSpatialEdgeFeature_mem_domain (side : Bool) (s : ℝ) :
    (χ (s, roundGraphSpatialTraceTime side), 0) ∈ dom := by
  refine ⟨roundGraphSpatialFiberDerivative_center_injective G φ u T _, ?_⟩
  rw [roundGraphSpatialEdgeFeature_eq_inclusion G φ u T]
  exact sphereProductInclusion_mem_ambientOpen D _

/-- The centre vertical derivative on each edge is the literal frame
used in the definition of the native trace plane. -/
theorem roundGraphSpatialVertical_eq_edgeFrame (side : Bool) (s : ℝ) (v : Fibre) :
    fiberDerivative F (χ (s, roundGraphSpatialTraceTime side), 0) v = dι (point side s) (frame side s v) := by
  let q : Square := (stripParameter s, if side then chordFinish else chordStart)
  have hq : χ (s, roundGraphSpatialTraceTime side) = roundGraphSpatialFeatures G φ u T q := by
    unfold roundGraphSpatialFeatureMap
    rw [sideCoord]
  have hP : point side s = u.map q := roundGraphSpatialEdgePoint_eq_section G φ u side s
  have hE : (show Fibre from roundGraphSpatialCentreFrame G φ u T q v) =
      (show Fibre from frame side s v) := by
    have h := roundGraphSpatialCentreFrame_apply G φ u T q v
    cases side
    · let A := roundGraphHeightPairData G φ X Y
      let R := TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y d) 0)
      have hR : (R : P → P) = id := by
        funext y
        have hFlow := chordFlow_eq_productRotation_of_height A _
          (roundGraphHeightPairData_vectorField G φ X Y) 0 0
        rw [sub_zero] at hFlow
        exact (congrFun hFlow y).symm.trans (chordFlow_self A 0 y)
      change _ = mfderiv Iₛ Iₛ (R : P → P)
        (heightGraphStripStraightenedMap G X Y φ u q) (T.tangentFromModel q v) at h
      rw [hR, mfderiv_id] at h
      exact h
    · exact h.trans (DFunLike.congr_fun
        (Diffeomorph.mfderivToContinuousLinearEquiv_coe
          (TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)) _) _).symm
  rw [hq, roundGraphSpatialVertical_eq_centreFrame]
  let L (p : P) (w : Fibre) : Ambient := dι p w
  exact (congrArg (L (u.map q)) hE).trans (congrArg (fun p ↦ L p (frame side s v)) hP.symm)

include X Y in
private def sideAxisModule (side : Bool) : Submodule ℝ (D → Fin 3 → ℝ) :=
  graphCompatibleAxisModule G φ (V2.decoration (if side then Y else X))

include T in
private def roundGraphSpatialTraceLinear (side : Bool) (s : ℝ) :
    sideAxisModule G φ (X := X) (Y := Y) side →ₗ[ℝ] Fibre :=
  let a := (χ (s, roundGraphSpatialTraceTime side), 0)
  (roundGraphSpatialRead G φ u a).toLinearMap.comp
    ((graphAxisAmbientVelocity (F a)).comp (sideAxisModule G φ (X := X) (Y := Y) side).subtype)

private theorem roundGraphSpatialTraceLinear_range (side : Bool) (s : ℝ) :
    LinearMap.range (roundGraphSpatialTraceLinear G φ u T side s) = planes side s := by
  let a := (χ (s, roundGraphSpatialTraceTime side), (0 : Fibre))
  let y := point side s
  let e := frame side s
  let k := V2.decoration (if side then Y else X)
  let D₀ := roundGraphSpatialTraceLinear G φ u T side s
  have hB := roundGraphSpatialEdgePoint_support G φ u side s
  have hR (v : Fibre) : roundGraphSpatialRead G φ u a (dι y (e v)) = v := by
    change roundGraphSpatialRead G φ u (χ (s, roundGraphSpatialTraceTime side), 0)
      (dι y (e v)) = v
    rw [← roundGraphSpatialVertical_eq_edgeFrame G φ u T side s v]
    exact roundGraphSpatialRead_apply G φ u _ (roundGraphSpatialEdgeFeature_mem_domain G φ u T side s) v
  have hApply (η : sideAxisModule G φ (X := X) (Y := Y) side) :
      D₀ η = roundGraphSpatialRead G φ u a (graphAxisAmbientVelocity (sphereProductInclusion D y) η.val) := by
    change roundGraphSpatialRead G φ u a (graphAxisAmbientVelocity (F a) η.val) = _
    rw [roundGraphSpatialEdgeFeature_eq_inclusion G φ u T side s]
  ext v
  rw [roundGraphSpatialPlanes_mem G φ u T side s]
  change (∃ η, D₀ η = v) ↔ (graphBranes G φ k).TangentAt y (e v)
  rw [graphTangentAt_iff_exists_compatible_axis G φ k y hB]
  constructor
  · rintro ⟨η, rfl⟩
    let b : Ambient := fun d ↦ toLp 2 (η.val d)
    let v₀ := (σ).hamiltonianVectorField (sphereProductHeight b) y
    refine ⟨η, ?_⟩
    have hη : graphAxisAmbientVelocity (sphereProductInclusion D y) η.val = dι y v₀ :=
      (graphAxisAmbientVelocity_eq_heightField _ _).trans (spatialAmbientHeightField_eq D b y)
    have hD₀ : D₀ η = e.symm v₀ := by
      rw [hApply, hη]
      exact (congrArg (fun z ↦ roundGraphSpatialRead G φ u a (dι y z))
        (e.apply_symm_apply v₀)).symm.trans (hR _)
    rw [hD₀, e.apply_symm_apply]
    exact hη
  · rintro ⟨η, hη⟩
    refine ⟨η, ?_⟩
    rw [hApply, show graphAxisAmbientVelocity (sphereProductInclusion D y) η.val =
      dι y (e v) from hη]
    exact hR v

/-- A smooth finite family spanning the exact moving native trace plane
along the entire corresponding edge. -/
theorem exists_roundGraphSpatialTraceSpan (side : Bool) :
    ∃ (n : ℕ) (v : Fin n → ℝ → Fibre),
      (∀ i, ContDiff ℝ ∞ (v i)) ∧ ∀ s, Submodule.span ℝ (range fun i ↦ v i s) = planes side s := by
  classical
  let A := sideAxisModule G φ (X := X) (Y := Y) side
  let b := Module.finBasis ℝ A
  let a (s : ℝ) := (χ (s, roundGraphSpatialTraceTime side), (0 : Fibre))
  let v i s := roundGraphSpatialTraceLinear G φ u T side s (b i)
  refine ⟨finrank ℝ A, v, ?_, ?_⟩
  · intro i
    let t := roundGraphSpatialTraceTime side
    have hside : ∀ s : ℝ, (s, t) ∈ closedStrip := by
      intro s
      cases side <;> simp [closedStrip, t, roundGraphSpatialTraceTime]
    have hχ : ContDiff ℝ ∞ (fun s : ℝ ↦ χ (s, t)) :=
      contDiffOn_univ.1 ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun s _ ↦ hside s))
    have hA : ContDiff ℝ ∞ a := hχ.prodMk contDiff_const
    have hA' : MapsTo a univ dom :=
      fun s _ ↦ roundGraphSpatialEdgeFeature_mem_domain G φ u T side s
    have hread := (contDiffOn_roundGraphSpatialRead G φ u).comp hA.contDiffOn hA'
    let c : Ambient := fun d ↦ toLp 2 ((b i).val d)
    have hval : ContDiff ℝ ∞ (fun s : ℝ ↦ spatialAmbientHeightField D c (F (a s))) :=
      (spatialAmbientHeightField D c).contDiff.comp ((contDiff_roundGraphSpatialAmbient G φ u).comp hA)
    apply contDiffOn_univ.1
    refine (hread.clm_apply hval.contDiffOn).congr ?_
    intro s _
    change roundGraphSpatialRead G φ u (a s) (graphAxisAmbientVelocity (F (a s)) (b i).val) =
      roundGraphSpatialRead G φ u (a s) (spatialAmbientHeightField D c (F (a s)))
    rw [graphAxisAmbientVelocity_eq_heightField]
  · intro s
    let D₀ := roundGraphSpatialTraceLinear G φ u T side s
    have h := congrArg (Submodule.map D₀) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp', Submodule.map_top] at h
    exact h.trans (roundGraphSpatialTraceLinear_range G φ u T side s)

end JainFirst.Floer.V4
