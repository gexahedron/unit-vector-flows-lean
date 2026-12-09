module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialComplexBoundaryPlanes
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialAlignedComplexPlanes
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
public import JainFirst.LabelledSquareDenseMaslovEvaluation
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialComplexBoundaryPlanes
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCommonComplexFrames
import all JainFirst.Native.SliceStationaryStrips

/-!
# The canonical closed integer of the actual native boundary-frame loop

The four finite boundary-plane identities identify the scalar determinant
quotient with the canonical labelled class. Density supplies its compactified
endpoints. A fixed complex model change and a fixed change of reference real
form both cancel from the same four signed factors.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer StripProductTransport JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  (S : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "edge" b:max => ite (b = true) chordFinish chordStart
local notation "endQ" d:arg t:arg => stripCompactEndPoint d t
local notation "mid" => stripTransportMidpoint

/-- The actual closed labelled square difference has the integer degree of
its native unfrozen boundary frames. Only actual finite tangent-plane data
and actual common-end frame comparisons enter the argument. -/
theorem graphClosedDeterminantMaslov_eq_unfrozenDegree {n : ℕ}
    (e f : Fibre ≃L[ℝ] H (n + 1))
    (he : ∀ x, e (StripProductTransport.modelStructure
      (u := heightGraphStripStraightenedMap G X Y φ u) x) = Complex.I • e x)
    (hf : ∀ x, f (StripProductTransport.modelStructure
      (u := heightGraphStripStraightenedMap G X Y φ v) x) = Complex.I • f x)
    (a : H (n + 1) ≃L[ℂ] (D → ℂ))
    (C : Square → H (n + 1) ≃L[ℂ] H (n + 1))
    (hCi : Continuous (fun z : Square × H (n + 1) ↦ (C z.1).symm z.2))
    (hT : ∀ (d : Bool) (t : ChordInterval), T.matrixMap (endQ d t) = T.matrixMap (endQ d mid))
    (hS : ∀ (d : Bool) (t : ChordInterval), S.matrixMap (endQ d t) = S.matrixMap (endQ d mid))
    (hp : ∀ d : Bool,
      heightGraphStripStraightenedMap G X Y φ u (endQ d mid) =
      heightGraphStripStraightenedMap G X Y φ v (endQ d mid))
    (hC : ∀ (d : Bool) (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (modelComparison T S (endQ d mid) (endQ d mid) x))
    (hleft : ∀ t, u.map (0, t) = v.map (0, t))
    (hright : ∀ t, u.map (1, t) = v.map (1, t))
    (E₀ E₁ : Bool → ChordInterval → H (n + 1) ≃L[ℂ] H (n + 1))
    (hE₀ : ∀ b s, (realSubspace (Fin (n + 1))).map
      ((E₀ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      ((roundGraphSpatialPlanes G φ u T b s).map e.toLinearMap).map
        ((C (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ))
    (hE₁ : ∀ b s, (realSubspace (Fin (n + 1))).map
      ((E₁ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (roundGraphSpatialPlanes G φ v S b s).map f.toLinearMap)
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) :
    graphClosedDeterminantMaslov G φ
      (closedSignedSquareDifference (X := TopCat.of (D → UnitSphere)) (V2.graphLabels G)
        (V2.decoration X) (V2.decoration Y) u.map v.map
        u.atLower u.atUpper v.atLower v.atUpper hleft hright) = Circle.degree Γ := by
  let R := (realSubspace (Fin (n + 1))).map (a.toLinearMap.restrictScalars ℝ)
  have hR : IsComplexRealForm R :=
    isComplexRealForm_map_modelEquiv a isMaximalTotallyReal_realSubspace
  let A (b : Bool) (t : ChordInterval) := complexFrameConjugate a (E₀ b t)
  let B (b : Bool) (t : ChordInterval) := complexFrameConjugate a (E₁ b t)
  obtain ⟨A', B', hA', hB', hPhase⟩ := exists_sameReference_complexBoundaryFrames
    (sphereProductComplexRealReference_isComplexRealForm D) hR A B
  let Φ := roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C
  let Ψ := roundGraphSpatialComplexFrame G φ v S (f.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines f hf a)
  have hΦ := continuous_roundGraphSpatialAlignedFirstComplexFrame_totalSpace G φ u T e he a C hCi
  have hΨ := continuous_roundGraphSpatialComplexFrame_totalSpace G φ v S
    (f.trans (realComplexReadout a)) (modelCoordinates_readout_intertwines f hf a)
  have hEnds (d : Bool) (t : ChordInterval) :=
    roundGraphSpatialCommonDeterminantFrames_eq_on_end_faces
      G φ u v T S e f he hf a C hCi hT hS hp hC d t
  have heMap (K : Submodule ℝ Fibre) :
      (K.map e.toLinearMap).map (a.toLinearMap.restrictScalars ℝ) =
      K.map (e.trans (realComplexReadout a)).toLinearMap := by
    rw [← Submodule.map_comp]
    congr 1
  have hfMap (K : Submodule ℝ Fibre) :
      (K.map f.toLinearMap).map (a.toLinearMap.restrictScalars ℝ) =
      K.map (f.trans (realComplexReadout a)).toLinearMap := by
    rw [← Submodule.map_comp]
    congr 1
  have hLeftFrame : ∀ t, squaredDeterminantFrame (sphereProductComplexTangentCore D)
      u.map Φ hΦ (0, t) = squaredDeterminantFrame (sphereProductComplexTangentCore D)
      v.map Ψ hΨ (0, t) := by
    intro t
    exact hEnds false t
  have hRightFrame : ∀ t, squaredDeterminantFrame (sphereProductComplexTangentCore D)
      u.map Φ hΦ (1, t) = squaredDeterminantFrame (sphereProductComplexTangentCore D)
      v.map Ψ hΨ (1, t) := by
    intro t
    exact hEnds true t
  have hAP (b : Bool) (s : ℝ) :
      ((sphereProductComplexRealReference D).map
        ((A' b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((Φ (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ) =
      graphBraneComplexTangentPlane G φ (V2.decoration (if b then Y else X))
        (roundGraphSpatialLabelPoint G u b (stripParameter s)) := by
    rw [hA']
    change ((R.map ((complexFrameConjugate a (E₀ b (stripParameter s))).toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ)) = _
    rw [complexFrameConjugate_plane, hE₀]
    rw [roundGraphSpatialAlignedFirstComplexFrame_map_compensatedPlane G φ u T e he a C]
    have h := roundGraphSpatialComplexFrame_map_plane G φ u T
      (e.trans (realComplexReadout a)) (modelCoordinates_readout_intertwines e he a) b s
    rw [heMap]
    exact h
  have hBP (b : Bool) (s : ℝ) :
      ((sphereProductComplexRealReference D).map
        ((B' b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((Ψ (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ) =
      graphBraneComplexTangentPlane G φ (V2.decoration (if b then Y else X))
        (roundGraphSpatialLabelPoint G v b (stripParameter s)) := by
    rw [hB']
    change ((R.map ((complexFrameConjugate a (E₁ b (stripParameter s))).toLinearMap.restrictScalars ℝ)).map
      ((Ψ (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ)) = _
    rw [complexFrameConjugate_plane, hE₁]
    have h := roundGraphSpatialComplexFrame_map_plane G φ v S
      (f.trans (realComplexReadout a)) (modelCoordinates_readout_intertwines f hf a) b s
    rw [hfMap]
    exact h
  apply closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes
    (X := TopCat.of (D → UnitSphere)) (F := D → ℂ) (ι := V2.Label)
    (sphereProductComplexTangentCore D) (V2.graphLabels G) (graphBraneDeterminantSection G φ)
    (graphBraneComplexTangentPlane G φ) (graphBraneComplexTangentPlane_isComplexRealForm G φ)
    (sphereProductComplexRealReference_isComplexRealForm D) (graphBraneDeterminantSection_ray G φ)
    (continuous_graphBraneDeterminantSection G φ) (graphBraneDeterminantSection_ne_zero G φ)
    stripParameter denseRange_stripParameter (V2.decoration X) (V2.decoration Y)
    u.map v.map u.atLower u.atUpper v.atLower v.atUpper hleft hright Φ Ψ hΦ hΨ
    hLeftFrame hRightFrame A' B' Γ
  · intro t
    exact (hΓ t).trans ((congrFun (relativeComplexFramePhase_conjugate a E₀ E₁) t).symm.trans
      (hPhase t).symm)
  · simpa [roundGraphSpatialLabelPoint] using hAP false
  · simpa [roundGraphSpatialLabelPoint] using hAP true
  · simpa [roundGraphSpatialLabelPoint] using hBP false
  · simpa [roundGraphSpatialLabelPoint] using hBP true

end JainFirst.Floer.V4
