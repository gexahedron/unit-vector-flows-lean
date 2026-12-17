module

public import JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle
public import JainFirst.Pairwise.TrineSpatialChordDeterminantSection
public import JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase
import all JainFirst.Floer.StripDomain
import all JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle
import all JainFirst.Pairwise.TrineNativeSignedBlockClass

/-!
# The geometric index and its explicit chord correction

The actual analytic boundary frames and the actual squared-determinant
section of a native strip determine its Thom winding.  The full index is
this winding plus the difference of two chord corrections.  Each correction
retains the fixed modal term, the prescribed endpoint angle, the compatible
round-frame prism, and the actual determinant-section path at that chord.
The corrections agree at matched physical chords.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Q" => I × I
local notation "Line" => blockDeterminantSquareCore
local notation "Thom" => thomPair ℂ blockDeterminantSquareCore.Fiber
local notation "side" out:max => (if out then (0 : I) else 1)
local notation "edge" b:max => (if b then (1 : I) else 0)

variable {ε : ℝ} {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool}

/-- Actual geometric data constructed from the coherent analytic boundary
angle and the prescribed determinant sections. All maps and boundary planes
refer to the original native strip and its chosen physical readout. -/
structure TrineSpatialGeometricIndexData (C : TrineChordEndNormalization ε)
    (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    (R : TrineSpatialHeightModelReadout u T k) (index : ℤ) where
  endPoint : ∀ (out : Bool) t, (if out then output else input).val t =
    globalArcEndPoint (k out).1 (k out).2
  frame : Bool → I → H ≃L[ℂ] H
  continuous : ∀ b, Continuous fun t ↦ (frame b t : H →L[ℂ] H)
  plane : ∀ b s, trineMaslovFramePlane (frame b (stripParameter s)) = R.planes b s
  endPlane : ∀ out b, trineMaslovFramePlane (frame b (side out)) = R.endPlanes out b
  isotropic : ∀ b t v, v ∈ trineMaslovFramePlane (frame b t) →
    ∀ w ∈ trineMaslovFramePlane (frame b t), form v w = 0
  square : squareBoundaryPair ⟶ Thom
  projection : ∀ q, (TopPair.Hom.fst square q).proj = trineSpatialIndexedMap u.map q
  horizontalSection : ∀ (b : Bool) t, TopPair.Hom.fst square (t, edge b) =
    (⟨trineSpatialIndexedMap u.map (t, edge b),
      blockDeterminantSectionVector 0 (!b) (trineSpatialIndexedMap u.map (t, edge b))⟩ : blockDeterminantSquareCore.TotalSpace)
  endSection : ∀ out t, TopPair.Hom.fst square (side out, t) = trineChordDeterminantPath (k out) t
  indexAngle : (index : ℝ) * (2 * Real.pi) =
    ((C.modalIndex (k true) - C.modalIndex (k false) : ℤ) : ℝ) * (2 * Real.pi) +
      trineBoundaryFrameAngle frame continuous -
      2 * (∑ i, C.angle (k false) i) + 2 * ∑ i, C.angle (k true) i

variable (C : TrineChordEndNormalization ε) (form : SymplecticForm H)
  (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (R : TrineSpatialHeightModelReadout u T k) (index : ℤ)

/-- The coherent boundary-angle theorem and actual chord-section extension
construct the geometric data; no winding comparison is supplied. -/
theorem nonempty_trineSpatialGeometricIndexData
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (hAngle : TrineSpatialCoherentBoundaryAngleRealization C R index) :
    Nonempty (TrineSpatialGeometricIndexData C form hform R index) := by
  obtain ⟨W, F, hF, hW, hP, hL, hR, _, hIndex⟩ := hAngle
  have hPlane (b : Bool) (s : ℝ) : trineMaslovFramePlane (F b (stripParameter s)) = R.planes b s :=
    hP b s
  have hIsoFinite (b : Bool) (s : ℝ) : form.IsIsotropic (trineMaslovFramePlane (F b (stripParameter s))) := by
    rw [hPlane]
    exact (trineMaslovNormalizedPlanes_lagrangian u.map T R.nativeReadout (trineMaslovStripSupport u)
      form (R.nativeReadout_area form hform) b s).isIsotropic
  have hIso (b : Bool) (t : I) (v : H) (hv : v ∈ trineMaslovFramePlane (F b t))
      (w : H) (hw : w ∈ trineMaslovFramePlane (F b t)) : form v w = 0 :=
    trineMaslovFramePlane_isotropic_of_finite form hform (F b) (hF b) (hIsoFinite b) t v hv w hw
  have hEndPlane (out b : Bool) : trineMaslovFramePlane (F b (side out)) = R.endPlanes out b := by
    cases out
    · exact (congrArg trineMaslovFramePlane (hR b)).trans
        ((realSubspace_map_stripUnitaryComplexFrame (W b true)).trans (hW b true))
    · exact (congrArg trineMaslovFramePlane (hL b)).trans
        ((realSubspace_map_stripUnitaryComplexFrame (W b false)).trans (hW b false))
  have hMap (q : Q) : trineSpatialIndexedMap u.map q = trineNativeBlockMap (u.map q) := by
    rw [trineSpatialIndexedMap_apply]
    rfl
  obtain ⟨f, hp, hb, ht, hl, hr⟩ := exists_trineStripChordDeterminantSection u k ha
    (R.roundDeterminantFrame form hform) (R.roundDeterminantFrame_ne_zero form hform)
    (fun q ↦ (R.roundDeterminantFrame_proj form hform q).trans (hMap q))
  simp_rw [← hMap] at hp hb ht
  have hIdx : (index : ℝ) * (2 * Real.pi) =
      ((C.modalIndex (k true) - C.modalIndex (k false) : ℤ) : ℝ) * (2 * Real.pi) +
        trineBoundaryFrameAngle F hF -
        2 * (∑ i, C.angle (k false) i) + 2 * ∑ i, C.angle (k true) i := by
    rw [trineBoundaryFrameAngle_eq_sub]
    exact hIndex
  exact ⟨⟨ha, F, hF, hPlane, hEndPlane, hIso, f, hp,
    fun b t ↦ by
      cases b
      · exact hb t
      · exact ht t,
    fun out t ↦ by
      cases out
      · exact hr t
      · exact hl t, hIdx⟩⟩

namespace TrineSpatialGeometricIndexData

variable {C form hform R index}
  (G : TrineSpatialGeometricIndexData C form hform R index)

/-- The actual transported boundary frame at the round end of the
compatible-structure homotopy. -/
def roundFrame (b : Bool) (t : I) : H ≃L[ℂ] H :=
  trineRoundPhaseFrame form hform (R.roundGauge form hform) (R.roundGauge_area form hform)
    G.frame G.isotropic b (1, t)

theorem roundFrame_continuous (b : Bool) :
    Continuous fun t ↦ (G.roundFrame b t : H →L[ℂ] H) :=
  (trineRoundPhaseFrame_continuous form hform (R.roundGauge form hform)
    (R.roundGauge_continuous form hform) (R.roundGauge_area form hform)
    G.frame G.continuous G.isotropic b).comp (continuous_const.prodMk continuous_id)

theorem roundFrame_plane (b : Bool) (s : ℝ) :
    trineMaslovFramePlane (G.roundFrame b (stripParameter s)) =
      (R.planes b s).map (R.roundGauge form hform (1, (stripParameter s, edge b))).toLinearMap := by
  rw [roundFrame, trineRoundPhaseFrame_plane, G.plane]

/-- The literal square of determinant phases during the round change. -/
def prism : C(I × I, Circle) :=
  trineRoundPhasePrism form hform (R.roundGauge form hform)
    (R.roundGauge_continuous form hform) (R.roundGauge_area form hform)
    G.frame G.continuous G.isotropic

/-- The coefficient path at the specified complete chord face. -/
def endPhase (out : Bool) : C(I, Circle) :=
  framedSquareEndPhase (X := TopCat.of (Fin 3 → UnitSphere)) Line G.square
    (R.roundDeterminantFrame form hform) (R.roundDeterminantFrame_ne_zero form hform) G.projection (!out)

/-- The actual winding of the constructed determinant section. -/
def winding : ℤ := complexLineSectionWinding G.square orientedSquareRelativeClass

/-- The explicit correction at an original chord, including the round
coordinate prism and the prescribed determinant-section trace. -/
def correction (out : Bool) : ℝ :=
  (C.modalIndex (k out) : ℝ) * (2 * Real.pi) + 2 * ∑ i, C.angle (k out) i +
    circlePathAngle (G.prism.comp ⟨fun t ↦ (t, side out), continuous_id.prodMk continuous_const⟩) +
    circlePathAngle (G.endPhase out)

/-- The full analytic index is the genuine section winding plus the
explicit output-minus-input correction. -/
theorem index_eq_winding_add_corrections :
    (index : ℝ) * (2 * Real.pi) = (G.winding : ℝ) * (2 * Real.pi) +
      G.correction true - G.correction false := by
  have hRead := R.roundSectionHorizontalAngle form hform G.square G.projection G.horizontalSection
    G.roundFrame G.roundFrame_continuous G.roundFrame_plane
  have hSquare := complexLineSectionWinding_framedSquare_angles
    (X := TopCat.of (Fin 3 → UnitSphere)) Line G.square
    (R.roundDeterminantFrame form hform) (R.roundDeterminantFrame_ne_zero form hform) G.projection
  rw [hRead] at hSquare
  have hPrism := trineRoundPhasePrism_angle form hform (R.roundGauge form hform)
    (R.roundGauge_continuous form hform) (R.roundGauge_area form hform)
    G.frame G.continuous G.isotropic (R.roundGauge_zero form hform)
  have hIndex := G.indexAngle
  simp only [Int.cast_sub] at hIndex
  rw [sub_mul] at hIndex
  dsimp only [winding, correction, endPhase, Bool.not_true, Bool.not_false]
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  change trineBoundaryFrameAngle G.roundFrame G.roundFrame_continuous -
    trineBoundaryFrameAngle G.frame G.continuous =
    circlePathAngle (G.prism.comp ⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩) -
      circlePathAngle (G.prism.comp ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩) at hPrism
  linarith only [hSquare, hPrism, hIndex]

end TrineSpatialGeometricIndexData

end JainFirst.Pairwise.TrineAmbient
