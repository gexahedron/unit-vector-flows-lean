module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Common determinant frames at the ends of two actual strips

A common complex coordinate space reads both native tangent models. A continuous
complex gauge whose endpoint values are the actual geometric frame comparisons
then aligns their extending determinant frames on the whole vertical end faces.
Only the already constructed rotation transport and its endpoint constancy enter.
-/

public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4.StripProductTransport

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "mid" => stripTransportMidpoint
@[expose] def stripCompactEndPoint (d : Bool) (t : ChordInterval) : Square :=
  ((if d then chordFinish else chordStart), t)

local notation "endQ" d:arg t:arg => stripCompactEndPoint d t

/-- Equality of the actual rotation matrices also gives equality of the
represented sphere-product points. -/
theorem map_eq_of_matrixMap_eq
    {u : C(ChordInterval × ChordInterval, D → UnitSphere)}
    (T : StripProductTransport u) {q r : Square} (h : T.matrixMap q = T.matrixMap r) :
    u q = u r := by
  have hR : T.rotations q = T.rotations r := by
    funext d
    apply Subtype.ext
    exact congrFun h d
  rw [← T.rotation_base_eq q, ← T.rotation_base_eq r, hR]

variable {u v : C(ChordInterval × ChordInterval, D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)
  (e f : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] F)
  (he : ∀ x, e (modelStructure (u := u) x) = Complex.I • e x)
  (hf : ∀ x, f (modelStructure (u := v) x) = Complex.I • f x)

private def modelReadoutReal : F ≃L[ℝ] (D → ℂ) :=
  e.symm.trans (stripModelComplexCoordinates u)

omit [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] in
include he in
private theorem modelReadoutReal_intertwines (x : F) :
    modelReadoutReal (u := u) e (Complex.I • x) =
      Complex.I • modelReadoutReal (u := u) e x := by
  have hInv : e.symm (Complex.I • x) = modelStructure (u := u) (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  change stripModelComplexCoordinates u (e.symm (Complex.I • x)) = _
  rw [hInv, stripModelComplexCoordinates_intertwines]
  rfl

/-- The first strip supplies one fixed complex identification of the analytic
model with the sphere-product coordinate model. The same identification can
then be used for both strips. -/
def modelComplexReadout : F ≃L[ℂ] (D → ℂ) :=
  (LinearEquiv.ofBijective
    ((modelReadoutReal (u := u) e).toLinearMap.complexOfMapISmul
      (modelReadoutReal_intertwines e he))
    (by
      rw [LinearMap.coe_complexOfMapISmul]
      exact (modelReadoutReal (u := u) e).bijective)).toContinuousLinearEquiv

theorem modelComplexReadout_apply (x : F) :
    modelComplexReadout e he x = stripModelComplexCoordinates u (e.symm x) := by
  unfold modelComplexReadout
  change ((modelReadoutReal (u := u) e).toLinearMap.complexOfMapISmul
    (modelReadoutReal_intertwines e he)) x = _
  rw [LinearMap.coe_complexOfMapISmul]
  rfl

omit [FiniteDimensional ℂ F]

/-- A fixed complex readout, viewed as a real continuous linear equivalence. -/
@[expose] def realComplexReadout (a : F ≃L[ℂ] (D → ℂ)) : F ≃L[ℝ] (D → ℂ) where
  toLinearEquiv := a.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := a.continuous
  continuous_invFun := a.symm.continuous

include he in
/-- A fixed complex readout preserves the required model-structure identity. -/
theorem modelCoordinates_readout_intertwines (a : F ≃L[ℂ] (D → ℂ)) (x : Fibre) :
    (e.trans (realComplexReadout a)) (modelStructure (u := u) x) =
      Complex.I • (e.trans (realComplexReadout a)) x := by
  change a (e (modelStructure (u := u) x)) = Complex.I • a (e x)
  rw [he, map_smul]

variable (a : F ≃L[ℂ] (D → ℂ))
  (C : Square → F ≃L[ℂ] F)

/-- The second actual complex frame, with the supplied common-end gauge. -/
@[expose] def alignedComplexTangentFrame (q : Square) : (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  ((a.symm.trans (C q)).trans a).trans
    (complexTangentFrame S (f.trans (realComplexReadout a))
      (modelCoordinates_readout_intertwines f hf a) q)

theorem alignedComplexTangentFrame_apply (q : Square) (x : D → ℂ) :
    alignedComplexTangentFrame S f hf a C q x =
      complexTangentFrame S (f.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines f hf a) q (a (C q (a.symm x))) := rfl

theorem continuous_alignedComplexTangentFrame_totalSpace
    (hC : Continuous (fun z : Square × F ↦ C z.1 z.2)) :
    Continuous (fun z : Square × (D → ℂ) ↦
      (⟨v z.1, alignedComplexTangentFrame S f hf a C z.1 z.2⟩ :
        (sphereProductComplexTangentCore D).TotalSpace)) := by
  have hG := a.continuous.comp (hC.comp
    (continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)))
  exact (continuous_complexTangentFrame_totalSpace S (f.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines f hf a)).comp (continuous_fst.prodMk hG)

/-- The actual squared determinant of the aligned extending complex frame. -/
@[expose] def alignedDeterminantSquareFrame
    (hC : Continuous (fun z : Square × F ↦ C z.1 z.2)) :
    C(Square, (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace) :=
  squaredDeterminantFrame (sphereProductComplexTangentCore D) v
    (alignedComplexTangentFrame S f hf a C)
    (continuous_alignedComplexTangentFrame_totalSpace S f hf a C hC)

theorem alignedDeterminantSquareFrame_proj
    (hC : Continuous (fun z : Square × F ↦ C z.1 z.2)) (q : Square) :
    (alignedDeterminantSquareFrame S f hf a C hC q).proj = v q :=
  squaredDeterminantFrame_proj _ _ _ _ q

theorem alignedDeterminantSquareFrame_ne_zero
    (hC : Continuous (fun z : Square × F ↦ C z.1 z.2)) (q : Square) :
    (alignedDeterminantSquareFrame S f hf a C hC q).2 ≠ 0 :=
  squaredDeterminantFrameVector_ne_zero _ _ _ q

/-- At any common point, the literal geometric model comparison gives exact
equality of the extending complex frames. -/
theorem alignedComplexTangentFrame_eq_of_modelComparison
    {q r : Square} (hp : u q = v r)
    (hC : ∀ x : Fibre, C r (e x) = f (modelComparison T S q r x)) :
    alignedComplexTangentFrame S f hf a C r =
      complexTangentFrame T (e.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines e he a) q := by
  apply ContinuousLinearEquiv.ext
  funext x
  rw [alignedComplexTangentFrame_apply]
  have hread : a (C r (a.symm x)) =
      (f.trans (realComplexReadout a))
        (modelComparison T S q r ((e.trans (realComplexReadout a)).symm x)) := by
    change a (C r (a.symm x)) = a (f (modelComparison T S q r (e.symm (a.symm x))))
    rw [← hC, e.apply_symm_apply]
  rw [hread]
  exact complexTangentFrame_modelComparison T (e.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines e he a) S (f.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines f hf a) hp x

/-- Certified constancy of the rotation matrices upgrades the actual
midpoint comparison to equality along both complete end faces. -/
theorem alignedComplexTangentFrame_eq_on_end_faces
    (hT : ∀ (d : Bool) (t : ChordInterval), T.matrixMap (endQ d t) = T.matrixMap (endQ d mid))
    (hS : ∀ (d : Bool) (t : ChordInterval), S.matrixMap (endQ d t) = S.matrixMap (endQ d mid))
    (hp : ∀ d : Bool, u (endQ d mid) = v (endQ d mid))
    (hC : ∀ (d : Bool) (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (modelComparison T S (endQ d mid) (endQ d mid) x))
    (d : Bool) (t : ChordInterval) :
    alignedComplexTangentFrame S f hf a C (endQ d t) =
      complexTangentFrame T (e.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines e he a) (endQ d t) := by
  apply ContinuousLinearEquiv.ext
  funext x
  rw [alignedComplexTangentFrame_apply,
    complexTangentFrame_eq_of_matrixMap_eq S (f.trans (realComplexReadout a))
      (modelCoordinates_readout_intertwines f hf a)
      (map_eq_of_matrixMap_eq S (hS d t)) (hS d t),
    complexTangentFrame_eq_of_matrixMap_eq T (e.trans (realComplexReadout a))
      (modelCoordinates_readout_intertwines e he a)
      (map_eq_of_matrixMap_eq T (hT d t)) (hT d t)]
  have hread : a (C (endQ d t) (a.symm x)) =
      (f.trans (realComplexReadout a))
        (modelComparison T S (endQ d mid) (endQ d mid)
          ((e.trans (realComplexReadout a)).symm x)) := by
    change a (C (endQ d t) (a.symm x)) =
      a (f (modelComparison T S (endQ d mid) (endQ d mid) (e.symm (a.symm x))))
    rw [← hC, e.apply_symm_apply]
  rw [hread]
  exact complexTangentFrame_modelComparison T (e.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines e he a) S (f.trans (realComplexReadout a))
    (modelCoordinates_readout_intertwines f hf a) (hp d) x

/-- The squared determinant frames of two actual native strips agree on both
whole end faces after the geometric gauge alignment. -/
theorem alignedDeterminantSquareFrame_eq_on_end_faces
    (hCont : Continuous (fun z : Square × F ↦ C z.1 z.2))
    (hT : ∀ (d : Bool) (t : ChordInterval), T.matrixMap (endQ d t) = T.matrixMap (endQ d mid))
    (hS : ∀ (d : Bool) (t : ChordInterval), S.matrixMap (endQ d t) = S.matrixMap (endQ d mid))
    (hp : ∀ d : Bool, u (endQ d mid) = v (endQ d mid))
    (hC : ∀ (d : Bool) (t : ChordInterval) (x : Fibre),
      C (endQ d t) (e x) = f (modelComparison T S (endQ d mid) (endQ d mid) x))
    (d : Bool) (t : ChordInterval) :
    alignedDeterminantSquareFrame S f hf a C hCont (endQ d t) =
      determinantSquareFrame T (e.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines e he a) (endQ d t) := by
  have hp' : v (endQ d t) = u (endQ d t) :=
    (map_eq_of_matrixMap_eq S (hS d t)).trans
      ((hp d).symm.trans (map_eq_of_matrixMap_eq T (hT d t)).symm)
  apply TotalSpace.ext
  · exact hp'
  · apply heq_of_eq
    change LinearMap.det ((alignedComplexTangentFrame S f hf a C (endQ d t)).toLinearEquiv :
      (D → ℂ) →ₗ[ℂ] (D → ℂ)) ^ 2 =
      LinearMap.det ((complexTangentFrame T (e.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines e he a) (endQ d t)).toLinearEquiv :
          (D → ℂ) →ₗ[ℂ] (D → ℂ)) ^ 2
    rw [alignedComplexTangentFrame_eq_on_end_faces T S e f he hf a C hT hS hp hC]

end JainFirst.Floer.V4.StripProductTransport
