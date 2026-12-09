module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmReadout
public import JainFirst.Pairwise.MixedStageRelativeEuclideanReadout
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComparison
import all JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd

/-!
# Physical extending frames for the native chain readout

The original Euclidean boundary readout gives an extending frame in the actual
native tangent bundle. Common full-chord normalization aligns these frames on
opposite as well as equal end faces. The forward Hamiltonian differential and
the certified transports of the original strips remain in the construction.
-/

@[expose] public noncomputable section

open Bundle Complex Manifold Matrix Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis
open NativeSelectedStageChainFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "ℱ" => D → ℂ
local notation "𝔐" => D → UnitSphere
local notation "H" => EuclideanSpace ℂ (Fin (dimension (E := E) + 1))
local notation "Square" => ChordInterval × ChordInterval
local notation "edge" b:max => mixedStageRelativeEdge b
local notation "mid" => stripTransportMidpoint
local notation "Core" => sphereProductComplexTangentCore D

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E} {input output : mixedStageChord G data stage}
  (u : Strip data input output)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
  (R : BoundaryReadout G φ axes u T) (a : EuclideanSpace ℂ (Fin (dimension (E := E) + 1)) ≃L[ℂ] (Dart E → ℂ))

include G φ axes u T R a


/-- Read the same geometric fibre in the fixed ambient complex model. -/
def nativeCoordinates : Fibre ≃L[ℝ] ℱ := R.coords.trans (realComplexReadout a)

theorem nativeCoordinates_complex (y : Fibre) :
    nativeCoordinates G φ axes u T R a
        (modelStructure (u := (MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) y) =
      Complex.I • nativeCoordinates G φ axes u T R a y :=
  modelCoordinates_readout_intertwines R.coords R.complex a y

/-- The measured axial gauge, in the same ambient model. -/
def nativeGauge (q : Square) : ℱ ≃L[ℂ] ℱ :=
  complexFrameConjugate a (stripUnitaryComplexFrame (R.axial q.1))

theorem nativeGauge_continuous :
    Continuous fun q : Square ↦ (nativeGauge G φ axes u T R a q : ℱ →L[ℂ] ℱ) :=
  continuous_complexFrameConjugate a _
    ((Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp R.axial.continuous).comp continuous_fst)

/-- The actual extending physical frame, with the inverse measured gauge. -/
def nativeFrame (q : Square) : ℱ ≃L[ℂ] ℱ :=
  (nativeGauge G φ axes u T R a q).symm.trans
    (mixedStageRelativeComplexFrame G axes (MixedStageCompatibleCoreMap.ofStrip G u) T
      (nativeCoordinates G φ axes u T R a) (nativeCoordinates_complex G φ axes u T R a) q)

theorem nativeFrame_continuous :
    Continuous fun z : Square × ℱ ↦ (⟨u.map z.1, nativeFrame G φ axes u T R a z.1 z.2⟩ : (sphereProductComplexTangentCore D).TotalSpace) := by
  have hΦ := continuous_mixedStageRelativeComplexFrame_totalSpace G φ axes
    (MixedStageCompatibleCoreMap.ofStrip G u) T (nativeCoordinates G φ axes u T R a)
      (nativeCoordinates_complex G φ axes u T R a)
  have hInv : Continuous fun z : Square × ℱ ↦ (nativeGauge G φ axes u T R a z.1).symm z.2 :=
    ((continuous_stripComplexFrame_symm _ (nativeGauge_continuous G φ axes u T R a)).comp
      continuous_fst).clm_apply continuous_snd
  exact hΦ.comp (continuous_fst.prodMk hInv)

/-- The frame retains the exact original centre-frame map and its forward
Hamiltonian derivative. -/
theorem nativeFrame_apply (q : Square) (x : ℱ) :
    nativeFrame G φ axes u T R a q x =
      sphereProductComplexCoordinateFrame D (u.map q)
        (mixedStageCompatibleCoreSpatialCentreFrame G axes (MixedStageCompatibleCoreMap.ofStrip G u) T q
          (R.coords.symm ((stripUnitaryComplexFrame (R.axial q.1)).symm (a.symm x)))) := by
  change mixedStageRelativeComplexFrame G axes (MixedStageCompatibleCoreMap.ofStrip G u) T
    (nativeCoordinates G φ axes u T R a) (nativeCoordinates_complex G φ axes u T R a) q
      ((nativeGauge G φ axes u T R a q).symm x) = _
  rw [mixedStageRelativeComplexFrame_apply]
  congr 2
  change R.coords.symm (a.symm (a ((stripUnitaryComplexFrame (R.axial q.1)).symm (a.symm x)))) = _
  rw [a.symm_apply_apply]

variable {input' output' : mixedStageChord G data stage}
  (v : Strip data input' output')
  (S : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes))
  (R' : BoundaryReadout G φ axes v S)

/-- Actual shared-chord normalization aligns the native extending frames on
whole paired chord faces, including an input paired with an output. -/
theorem nativeFrame_end_eq
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hT : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) j) (T.coords j).matrix)
    (hS : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes) j) (S.coords j).matrix)
    (d e : Bool) (hchord : (if d then input else output) = (if e then input' else output'))
    (hread : ∀ y : Fibre,
      stripUnitaryComplexFrame (R.axial (edge d)) (R.coords y) =
        stripUnitaryComplexFrame (R'.axial (edge e))
          (R'.coords (modelComparison T S (edge d, mid) (edge e, mid) y))) (t : ChordInterval) :
    nativeFrame G φ axes u T R a (edge d, t) = nativeFrame G φ axes v S R' a (edge e, t) := by
  let U := (MixedStageCompatibleCoreMap.ofStrip G u).straightened axes
  let W := (MixedStageCompatibleCoreMap.ofStrip G v).straightened axes
  let q : Square := (edge d, t)
  let r : Square := (edge e, t)
  let q₀ : Square := (edge d, mid)
  let r₀ : Square := (edge e, mid)
  have hU (t' : ChordInterval) := mixedStageRelativeStraightenedEnds G axes u hH d t'
  have hW (t' : ChordInterval) := mixedStageRelativeStraightenedEnds G axes v hH e t'
  have hX : U q = W r := by
    change U (edge d, t) = W (edge e, t)
    rw [hU, hW, hchord]
  have hMap : u.map q = v.map r := by
    change (MixedStageCompatibleCoreMap.ofStrip G u).map q = (MixedStageCompatibleCoreMap.ofStrip G v).map r
    rw [← (MixedStageCompatibleCoreMap.ofStrip G u).straightened_forward axes q,
      ← (MixedStageCompatibleCoreMap.ofStrip G v).straightened_forward axes r]
    change chordFlow (mixedStageRoundData axes) 0 (t : ℝ) (U q) =
      chordFlow (mixedStageRoundData axes) 0 (t : ℝ) (W r)
    rw [hX]
  have hT' (y : Fibre) := stripProductTransport_tangentFromModel_const_end U T hT d hU t mid y
  have hS' (y : Fibre) := stripProductTransport_tangentFromModel_const_end W S hS e hW t mid y
  have hCmp (y : Fibre) : modelComparison T S q r y = modelComparison T S q₀ r₀ y := by
    apply (S.tangentFromModel r).injective
    calc
      _ = (T.tangentFromModel q y : Fibre) := tangentFromModel_modelComparison T S q r y
      _ = (T.tangentFromModel q₀ y : Fibre) := hT' y
      _ = (S.tangentFromModel r₀ (modelComparison T S q₀ r₀ y) : Fibre) :=
        (tangentFromModel_modelComparison T S q₀ r₀ y).symm
      _ = _ := (hS' _).symm
  apply ContinuousLinearEquiv.ext
  funext x
  let y := R.coords.symm ((stripUnitaryComplexFrame (R.axial (edge d))).symm (a.symm x))
  have hy : R'.coords.symm ((stripUnitaryComplexFrame (R'.axial (edge e))).symm (a.symm x)) =
      modelComparison T S q r y := by
    apply R'.coords.injective
    apply (stripUnitaryComplexFrame (R'.axial (edge e))).injective
    rw [R'.coords.apply_symm_apply, (stripUnitaryComplexFrame (R'.axial (edge e))).apply_symm_apply]
    rw [hCmp, ← hread]
    change a.symm x = stripUnitaryComplexFrame (R.axial (edge d))
      (R.coords (R.coords.symm ((stripUnitaryComplexFrame (R.axial (edge d))).symm (a.symm x))))
    rw [R.coords.apply_symm_apply, (stripUnitaryComplexFrame (R.axial (edge d))).apply_symm_apply]
  rw [nativeFrame_apply, nativeFrame_apply]
  change sphereProductComplexCoordinateFrame D (u.map q)
      (mixedStageCompatibleCoreSpatialCentreFrame G axes (MixedStageCompatibleCoreMap.ofStrip G u) T q y) =
    sphereProductComplexCoordinateFrame D (v.map r)
      (mixedStageCompatibleCoreSpatialCentreFrame G axes (MixedStageCompatibleCoreMap.ofStrip G v) S r
        (R'.coords.symm ((stripUnitaryComplexFrame (R'.axial (edge e))).symm (a.symm x))))
  rw [hy, hMap]
  congr 1
  change (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T q y) =
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes
      (MixedStageCompatibleCoreMap.ofStrip G v) S r (modelComparison T S q r y))
  rw [mixedStageCompatibleCoreSpatialCentreFrame_apply, mixedStageCompatibleCoreSpatialCentreFrame_apply,
    tangentFromModel_modelComparison]
  rw [hX]

end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
