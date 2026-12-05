module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary
public import JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmModels

/-!
# The actual native chain Maslov class equals the retained readout angles

This specializes the geometric chain evaluation to the original graph branes,
full Hamiltonian chords and supplied physical strip transports. The actual
native extending frames and Thom lifts are constructed. No Maslov/index or
Maslov/energy identification is supplied as a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Manifold Matrix Set TauCeti
open scoped BigOperators ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis
open NativeSelectedStageChainFredholm NativeSelectedStageChain
open Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "Dt" => Dart E
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "ℱ" => (Dart E → ℂ)
local notation "𝔐" => (Dart E → UnitSphere)
local notation "H" => EuclideanSpace ℂ (Fin (dimension (E := E) + 1))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "edge" b:max => mixedStageRelativeEdge b
local notation "mid" => stripTransportMidpoint
local notation "Core" => sphereProductComplexTangentCore (Dart E)

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E}

private theorem determinantFrame_end_eq
    {input output input' output' : mixedStageChord G data stage}
    (u : Strip data input output) (v : Strip data input' output')
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
    (S : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes))
    (R : BoundaryReadout G φ axes u T) (R' : BoundaryReadout G φ axes v S)
    (a : H ≃L[ℂ] ℱ)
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
    squaredDeterminantFrame Core u.map (nativeFrame G φ axes u T R a)
        (nativeFrame_continuous G φ axes u T R a) (edge d, t) =
      squaredDeterminantFrame Core v.map (nativeFrame G φ axes v S R' a)
        (nativeFrame_continuous G φ axes v S R' a) (edge e, t) := by
  have hu : u.map (edge d, t) = (if d then input else output).val t := by
    cases d
    · exact u.atOutput t
    · exact u.atInput t
  have hv : v.map (edge e, t) = (if e then input' else output').val t := by
    cases e
    · exact v.atOutput t
    · exact v.atInput t
  have hbase : u.map (edge d, t) = v.map (edge e, t) := by rw [hu, hv, hchord]
  apply TotalSpace.ext hbase
  apply heq_of_eq
  change (LinearMap.det (nativeFrame G φ axes u T R a (edge d, t)).toLinearMap) ^ 2 =
    (LinearMap.det (nativeFrame G φ axes v S R' a (edge e, t)).toLinearMap) ^ 2
  rw [nativeFrame_end_eq G φ axes u T R a v S R' hH hT hS d e hchord hread t]

omit [Fintype V] [DecidableEq E] in
/-- The native closed chain has precisely the signed source-minus-chain
square class used by the determinant-bundle calculation. -/
theorem stageClosedDifference_eq_signedSquare
    {input output : mixedStageChord G data stage} (u : Strip data input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G data stage)
    (v : ∀ i, Strip data (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    (stageClosedDifference G u inputs outputs v hOut hMatch hIn).val =
      signedSquareClass (mixedStageLabels G) none (some stage) u.map u.atLower u.atUpper -
        ∑ i, signedSquareClass (mixedStageLabels G) none (some stage) (v i).map (v i).atLower (v i).atUpper := by
  have he {i o : mixedStageChord G data stage} (w : Strip data i o) :
      mixedStagePairClassMap G stage w.polygonClass =
        signedSquareClass (mixedStageLabels G) none (some stage) w.map w.atLower w.atUpper := by
    rw [w.polygonClass_eq_signedSquareClass]
    change PolygonClass.map _ _ _ _ _ (signedSquareClass _ _ _ _ _ _) = _
    rw [signedSquareClass_map]
    rfl
  change mixedStagePairClassMap G stage (u.polygonClass - ∑ i, (v i).polygonClass) = _
  rw [map_sub, map_sum, he]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ he (v i)

/-- The actual closed native Maslov evaluation of a matched original chain
is the angle defect of its physical retained readouts. -/
theorem nativeClosedMaslov_eq_readoutAngle [Nonempty (Dart E)]
    {input output : mixedStageChord G data stage} (u : Strip data input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G data stage)
    (v : ∀ i, Strip data (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
    (S : ∀ i, StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G (v i)).straightened axes))
    (R : BoundaryReadout G φ axes u T) (R' : ∀ i, BoundaryReadout G φ axes (v i) (S i))
    (hH : data.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hT : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) j) (T.coords j).matrix)
    (hS : ∀ i j, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G (v i)).straightened axes) j) ((S i).coords j).matrix)
    (hReadOut : ∀ y : Fibre,
      stripUnitaryComplexFrame (R.axial (edge false)) (R.coords y) =
        stripUnitaryComplexFrame ((R' 0).axial (edge false))
          ((R' 0).coords (modelComparison T (S 0) (edge false, mid) (edge false, mid) y)))
    (hReadMatch : ∀ i : Fin N, ∀ y : Fibre,
      stripUnitaryComplexFrame ((R' i.castSucc).axial (edge true)) ((R' i.castSucc).coords y) =
        stripUnitaryComplexFrame ((R' i.succ).axial (edge false))
          ((R' i.succ).coords (modelComparison (S i.castSucc) (S i.succ) (edge true, mid) (edge false, mid) y)))
    (hReadIn : ∀ y : Fibre,
      stripUnitaryComplexFrame (R.axial (edge true)) (R.coords y) =
        stripUnitaryComplexFrame ((R' (Fin.last N)).axial (edge true))
          ((R' (Fin.last N)).coords (modelComparison T (S (Fin.last N)) (edge true, mid) (edge true, mid) y))) :
    (mixedStageClosedDeterminantMaslov G φ
      (stageClosedDifference G u inputs outputs v hOut hMatch hIn) : ℝ) * (2 * Real.pi) =
      R.angle - ∑ i, (R' i).angle := by
  have hdim : dimension (E := E) + 1 = Fintype.card (Dart E) := by
    have hp := Fintype.card_pos (α := Dart E)
    unfold dimension
    omega
  have hd : Module.finrank ℂ H = Module.finrank ℂ ℱ := by simp [hdim]
  let a : H ≃L[ℂ] ℱ := ContinuousLinearEquiv.ofFinrankEq hd
  let L' := (realSubspace (Fin (dimension (E := E) + 1))).map (a.toLinearMap.restrictScalars ℝ)
  have hL' : IsComplexRealForm L' :=
    isComplexRealForm_map_modelEquiv a isMaximalTotallyReal_realSubspace
  obtain ⟨Q, hQ⟩ := (sphereProductComplexRealReference_isComplexRealForm (Dart E)).exists_linearEquiv_map_eq hL'
  let Q₀ := Q.toContinuousLinearEquiv
  have hQ₀ : (sphereProductComplexRealReference (Dart E)).map (Q₀.toLinearMap.restrictScalars ℝ) = L' := hQ
  have hleft := determinantFrame_end_eq G φ axes u (v 0) T (S 0) R (R' 0) a
    hH hT (hS 0) false false hOut hReadOut
  have hright := determinantFrame_end_eq G φ axes u (v (Fin.last N)) T (S (Fin.last N)) R (R' (Fin.last N)) a
    hH hT (hS (Fin.last N)) true true hIn.symm hReadIn
  have hmatch (i : Fin N) := determinantFrame_end_eq G φ axes (v i.castSucc) (v i.succ)
    (S i.castSucc) (S i.succ) (R' i.castSucc) (R' i.succ) a
      hH (hS i.castSucc) (hS i.succ) true false (hMatch i) (hReadMatch i)
  have h := closedLabelledThomWinding_signedSquare_chain_eq_boundaryAngles
    (X := TopCat.of 𝔐) (ι := Option (Finset E))
    Core (mixedStageLabels G) (mixedStageDeterminantSquareSection G φ)
    (mixedStageComplexTangentPlane G φ) (mixedStageComplexTangentPlane_isComplexRealForm G φ)
    (sphereProductComplexRealReference_isComplexRealForm (Dart E))
    (mixedStageDeterminantSquareSection_ray G φ) (continuous_mixedStageDeterminantSquareSection G φ)
    (mixedStageDeterminantSquareSection_ne_zero G φ)
    stripParameter denseRange_stripParameter none (some stage)
    u.map (fun i ↦ (v i).map) u.atLower u.atUpper (fun i ↦ (v i).atLower) (fun i ↦ (v i).atUpper)
    (stageClosedDifference G u inputs outputs v hOut hMatch hIn)
    (stageClosedDifference_eq_signedSquare G u inputs outputs v hOut hMatch hIn)
    (nativeFrame G φ axes u T R a) (fun i ↦ nativeFrame G φ axes (v i) (S i) (R' i) a)
    (nativeFrame_continuous G φ axes u T R a) (fun i ↦ nativeFrame_continuous G φ axes (v i) (S i) (R' i) a)
    hleft hright hmatch
    (nativeBoundary G φ axes u T R a Q₀) (fun i ↦ nativeBoundary G φ axes (v i) (S i) (R' i) a Q₀)
    (nativeBoundary_continuous G φ axes u T R a Q₀)
    (fun i ↦ nativeBoundary_continuous G φ axes (v i) (S i) (R' i) a Q₀)
    (nativeBoundary_plane G φ axes u T R a Q₀ hQ₀ false)
    (nativeBoundary_plane G φ axes u T R a Q₀ hQ₀ true)
    (fun i ↦ nativeBoundary_plane G φ axes (v i) (S i) (R' i) a Q₀ hQ₀ false)
    (fun i ↦ nativeBoundary_plane G φ axes (v i) (S i) (R' i) a Q₀ hQ₀ true)
  simpa only [nativeBoundary_angle] using h

end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
