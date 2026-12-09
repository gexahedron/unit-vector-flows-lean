module

public import JainFirst.Pairwise.TrineSpatialHeightDeterminantReadout
public import JainFirst.Pairwise.TrineSpatialRoundPhasePrism
public import JainFirst.LabelledSquareMaslovReference
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Pairwise.TrineSpatialMaslovBoundary

/-!
# Actual horizontal determinant phases in the round frame

The tangent determinant sections on the two physical boundaries determine
the scalar coefficient phases in the extending round frame. The fixed
change of reference real form contributes one constant phase on both
boundaries. It therefore disappears from their signed angle difference.
The finite-strip plane identity suffices: continuity determines the two
compactified endpoint values as well.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TiltedTorus TrineReindex TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Q" => I × I
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "F" => Fin 3 → ℂ
local notation "edge" b:max => (if b then (1 : I) else 0)

/-- The fixed comparison between the tangent-section reference and the
Euclidean model reference. It is independent of the strip and its side. -/
def trineRoundFrameReferencePhase : Circle :=
  complexRealFormReferencePhase
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
    (isComplexRealForm_map_modelEquiv trineMaslovComplexModel
      (isMaximalTotallyReal_realSubspace (n := Fin 3)))

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)
  (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (f : squareBoundaryPair ⟶ thomPair ℂ blockDeterminantSquareCore.Fiber)
  (hp : ∀ q, (TopPair.Hom.fst f q).proj = trineSpatialIndexedMap u.map q)
  (hsection : ∀ (b : Bool) t,
    TopPair.Hom.fst f (t, edge b) =
      (⟨trineSpatialIndexedMap u.map (t, edge b),
        blockDeterminantSectionVector 0 (!b) (trineSpatialIndexedMap u.map (t, edge b))⟩ :
        blockDeterminantSquareCore.TotalSpace))
  (E' : Bool → I → H ≃L[ℂ] H)
  (hE' : ∀ b, Continuous fun t ↦ (E' b t : H →L[ℂ] H))
  (hplanes : ∀ (b : Bool) s,
    trineMaslovFramePlane (E' b (stripParameter s)) =
      (R.planes b s).map (R.roundGauge form hform (1, (stripParameter s, edge b))).toLinearMap)

include hsection hplanes in
/-- At every finite strip parameter, the actual boundary section has the
phase of its transported physical tangent plane, up to the fixed reference. -/
theorem TrineSpatialHeightModelReadout.roundSectionBoundaryPhase_finite
    (b : Bool) (s : ℝ) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (X := TopCat.of (Fin 3 → UnitSphere)) blockDeterminantSquareCore f (R.roundDeterminantFrame form hform)
        (R.roundDeterminantFrame_ne_zero form hform) hp)
      (squareBoundaryHorizontal (edge b) (by cases b <;> simp) (stripParameter s)) =
        trineRoundFrameReferencePhase * complexFrameSquaredPhase (E' b (stripParameter s)) := by
  let e := trineMaslovComplexModel
  let R₀ := (realSubspace (Fin 3)).map (e.toLinearMap.restrictScalars ℝ)
  have hR₀ : IsComplexRealForm R₀ :=
    isComplexRealForm_map_modelEquiv e (isMaximalTotallyReal_realSubspace (n := Fin 3))
  let p : stripLabels (vertexTorus 0) trine (!b) :=
    ⟨trineSpatialIndexedMap u.map (stripParameter s, edge b),
      (trineMaslovToIndexed_mem b _).mpr (trineMaslovStripSupport u b (stripParameter s))⟩
  have hP :
      (R₀.map ((complexFrameConjugate e (E' b (stripParameter s))).toLinearMap.restrictScalars ℝ)).map
        ((R.roundComplexFrame form hform (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ) =
          trineMaslovBlockComplexPlane (!b) p := by
    rw [complexFrameConjugate_plane]
    change ((trineMaslovFramePlane (E' b (stripParameter s))).map
      (e.toLinearMap.restrictScalars ℝ)).map
        ((R.roundComplexFrame form hform (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ) = _
    rw [hplanes]
    exact R.roundComplexFrame_map_plane form hform b s
  have hRay : ((TopPair.Hom.fst f (stripParameter s, edge b)).2 : ℂ) ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
        (trineMaslovBlockComplexPlane_isRealForm (!b) p) := by
    have hs := congrArg (fun z : blockDeterminantSquareCore.TotalSpace ↦ (z.2 : ℂ)) (hsection b (stripParameter s))
    rw [hs]
    exact trineMaslovBlockDeterminantSection_ray (!b) p
  have he := determinantSquareCoefficientPhase_eq_reference_mul_frame
    (X := TopCat.of (Fin 3 → UnitSphere))
    blockComplexTangentCore (trineSpatialIndexedMap u.map)
    (R.roundComplexFrame form hform) (R.roundComplexFrame_continuous form hform) f hp
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3)) hR₀
    (trineMaslovBlockComplexPlane_isRealForm (!b) p)
    (complexFrameConjugate e (E' b (stripParameter s)))
    (squareBoundaryHorizontal (edge b) (by cases b <;> simp) (stripParameter s)) hP hRay
  simpa only [TrineSpatialHeightModelReadout.roundDeterminantFrame,
    trineRoundFrameReferencePhase, complexFrameSquaredPhase_conjugate, e, R₀] using he

include hsection hE' hplanes in
/-- The actual phase identity extends to the whole compactified horizontal
edge, including both chord corners. -/
theorem TrineSpatialHeightModelReadout.roundSectionBoundaryPhase
    (b : Bool) (t : I) :
    scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (X := TopCat.of (Fin 3 → UnitSphere)) blockDeterminantSquareCore f (R.roundDeterminantFrame form hform)
        (R.roundDeterminantFrame_ne_zero form hform) hp)
      (squareBoundaryHorizontal (edge b) (by cases b <;> simp) t) =
        trineRoundFrameReferencePhase * complexFrameSquaredPhase (E' b t) := by
  let α : C(I, Circle) :=
    (scalarSquareBoundaryPhase
      (lineFrameCoefficientPairMap (X := TopCat.of (Fin 3 → UnitSphere)) blockDeterminantSquareCore f (R.roundDeterminantFrame form hform)
        (R.roundDeterminantFrame_ne_zero form hform) hp)).comp
      (squareBoundaryHorizontal (edge b) (by cases b <;> simp))
  let β : C(I, Circle) :=
    ⟨fun t ↦ trineRoundFrameReferencePhase * complexFrameSquaredPhase (E' b t),
      continuous_const.mul ((hE' b).normalizedDet.pow 2)⟩
  have he : (fun s : ℝ ↦ α (stripParameter s)) = fun s ↦ β (stripParameter s) := by
    funext s
    exact R.roundSectionBoundaryPhase_finite form hform f hp hsection E' hplanes b s
  exact congrFun (denseRange_stripParameter.equalizer α.continuous β.continuous he) t

include hsection hplanes in
/-- The two genuine horizontal coefficient angles equal the determinant
angle of the transported boundary frames. The common reference phase
contributes zero angle on each side. -/
theorem TrineSpatialHeightModelReadout.roundSectionHorizontalAngle :
    framedSquareHorizontalAngle (X := TopCat.of (Fin 3 → UnitSphere)) blockDeterminantSquareCore f (R.roundDeterminantFrame form hform)
      (R.roundDeterminantFrame_ne_zero form hform) hp = trineBoundaryFrameAngle E' hE' := by
  have hpath (b : Bool) :
      (scalarSquareBoundaryPhase
        (lineFrameCoefficientPairMap (X := TopCat.of (Fin 3 → UnitSphere)) blockDeterminantSquareCore f (R.roundDeterminantFrame form hform)
          (R.roundDeterminantFrame_ne_zero form hform) hp)).comp
        (squareBoundaryHorizontal (edge b) (by cases b <;> simp)) =
      (ContinuousMap.const I trineRoundFrameReferencePhase) *
        (⟨fun t ↦ complexFrameSquaredPhase (E' b t), (hE' b).normalizedDet.pow 2⟩ : C(I, Circle)) := by
    apply ContinuousMap.ext
    intro t
    exact R.roundSectionBoundaryPhase form hform f hp hsection E' hE' hplanes b t
  calc
    _ = circlePathAngle ((ContinuousMap.const I trineRoundFrameReferencePhase) *
          (⟨fun t ↦ complexFrameSquaredPhase (E' false t), (hE' false).normalizedDet.pow 2⟩ : C(I, Circle))) -
        circlePathAngle ((ContinuousMap.const I trineRoundFrameReferencePhase) *
          (⟨fun t ↦ complexFrameSquaredPhase (E' true t), (hE' true).normalizedDet.pow 2⟩ : C(I, Circle))) :=
      congrArg₂ (fun x y : C(I, Circle) ↦ circlePathAngle x - circlePathAngle y)
        (hpath false) (hpath true)
    _ = _ := by
      rw [circlePathAngle_mul, circlePathAngle_mul, circlePathAngle_const,
        zero_add, zero_add, trineBoundaryFrameAngle_eq_sub]

end JainFirst.Pairwise.TrineAmbient
