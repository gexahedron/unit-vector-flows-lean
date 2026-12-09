module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComparison
public import JainFirst.DeterminantSquareFrame
public import JainFirst.TangentDeterminantSection
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.DeterminantSquareSection
import all JainFirst.Floer.V4.PairExistence.StripProductTransportStructure

/-!
# Actual complex tangent and squared determinant frames of sphere-product strips

The round product structure is the pullback of the complex sphere structure.
Consequently the differential of the fixed sphere coordinates turns the actual
rotation frame into a complex frame of one ambient tangent bundle. Its induced
squared determinant frame is continuous and nonzero on the compactified square.
-/

public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A lifted vector is continuous in a pullback core precisely when its image
is continuous in the original bundle, with any continuous base map. -/
theorem continuous_lift_pullbackBundleCore_mk_iff
    {B X Y F ι : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (C : VectorBundleCore ℂ B F ι) (f : C(X, B)) (g : C(Y, X)) (v : Y → F) :
    Continuous (fun y ↦ (⟨g y, v y⟩ : (pullbackBundleCore C f).TotalSpace)) ↔
      Continuous (fun y ↦ (⟨f (g y), v y⟩ : C.TotalSpace)) := by
  simp only [continuous_iff_continuousAt, FiberBundle.continuousAt_totalSpace]
  have h (x : X) : trivializationAt F (pullbackBundleCore C f).Fiber x =
      (pullbackBundleCore C f).localTriv (C.indexAt (f x)) := rfl
  have h' (x : B) : trivializationAt F C.Fiber x = C.localTriv (C.indexAt x) := rfl
  have hfg (y : Y) : ContinuousAt (fun y ↦ f (g y)) y :=
    (f.continuous.comp g.continuous).continuousAt
  simp only [h, h', VectorBundleCore.localTriv_apply, true_and,
    g.continuous.continuousAt, hfg]
  rfl

namespace Floer.V4

open Floer

/-- The actual complex tangent atlas of the finite round sphere product. -/
def sphereProductComplexTangentCore (D : Type) [Fintype D] :=
  pullbackBundleCore (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
    (⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩ :
      C(D → UnitSphere, D → OnePoint ℂ))

/-- The real differential of the fixed complex sphere coordinates, read in the
preferred complex tangent coordinates. -/
def sphereProductComplexCoordinateFrame (D : Type) [Fintype D] (p : D → UnitSphere) :
    (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → ℂ) :=
  ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) p).trans
    (tangentSpaceCastModel 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D p))

theorem sphereProductComplexCoordinateFrame_apply (D : Type) [Fintype D]
    (p : D → UnitSphere) (x : D → EuclideanSpace ℝ (Fin 2)) :
    sphereProductComplexCoordinateFrame D p x =
      (mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) p x :
        D → ℂ) := by
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) x

/-- This is the defining compatibility of the round complex structure with
the fixed complex sphere coordinates. -/
theorem sphereProductComplexCoordinateFrame_intertwines (D : Type) [Fintype D]
    (p : D → UnitSphere) (x : TangentSpace (sphereProductModel D) p) :
    sphereProductComplexCoordinateFrame D p ((potentialProductStructure D).toEndomorphism p x) =
      Complex.I • sphereProductComplexCoordinateFrame D p x := by
  rw [sphereProductComplexCoordinateFrame_apply, sphereProductComplexCoordinateFrame_apply]
  exact (SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (potentialSphereCoordinates D)
    (SmoothAlmostComplexStructure.ofComplexManifold (D → ℂ) (D → OnePoint ℂ)) p x).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _)

/-- A fixed complex coordinate identification of the model tangent at the
central point of a compactified strip. -/
def stripModelComplexCoordinates {D : Type} [Fintype D]
    (u : C(ChordInterval × ChordInterval, D → UnitSphere)) :
    (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → ℂ) :=
  sphereProductComplexCoordinateFrame D (u (stripTransportMidpoint, stripTransportMidpoint))

theorem stripModelComplexCoordinates_intertwines {D : Type} [Fintype D]
    (u : C(ChordInterval × ChordInterval, D → UnitSphere))
    (x : D → EuclideanSpace ℝ (Fin 2)) :
    stripModelComplexCoordinates u (StripProductTransport.modelStructure (u := u) x) =
      Complex.I • stripModelComplexCoordinates u x := by
  exact sphereProductComplexCoordinateFrame_intertwines D
    (u (stripTransportMidpoint, stripTransportMidpoint)) x

namespace StripProductTransport

variable {D : Type} [Fintype D]

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D

variable {u : C(ChordInterval × ChordInterval, D → UnitSphere)}
  (T : StripProductTransport u)
  (e : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → ℂ))
  (he : ∀ x, e (modelStructure (u := u) x) = Complex.I • e x)

private def complexFrameReal (q : Square) : (D → ℂ) ≃L[ℝ] (D → ℂ) :=
  e.symm.trans ((T.tangentFromModel q).trans (sphereProductComplexCoordinateFrame D (u q)))

include he in
private theorem complexFrameReal_intertwines (q : Square) (x : D → ℂ) :
    complexFrameReal T e q (Complex.I • x) = Complex.I • complexFrameReal T e q x := by
  have hInv : e.symm (Complex.I • x) = modelStructure (u := u) (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  change sphereProductComplexCoordinateFrame D (u q)
    (T.tangentFromModel q (e.symm (Complex.I • x))) = _
  rw [hInv, tangentFromModel_intertwines,
    sphereProductComplexCoordinateFrame_intertwines]
  rfl

/-- The complex frame obtained from the literal differential of the product
rotations and the fixed complex sphere coordinates. -/
def complexTangentFrame (q : Square) : (D → ℂ) ≃L[ℂ] (D → ℂ) :=
  (LinearEquiv.ofBijective
    ((complexFrameReal T e q).toLinearMap.complexOfMapISmul
      (complexFrameReal_intertwines T e he q))
    (by
      rw [LinearMap.coe_complexOfMapISmul]
      exact (complexFrameReal T e q).bijective)).toContinuousLinearEquiv

theorem complexTangentFrame_apply (q : Square) (x : D → ℂ) :
    complexTangentFrame T e he q x =
      sphereProductComplexCoordinateFrame D (u q) (T.tangentFromModel q (e.symm x)) := by
  unfold complexTangentFrame
  change ((complexFrameReal T e q).toLinearMap.complexOfMapISmul
    (complexFrameReal_intertwines T e he q)) x = _
  rw [LinearMap.coe_complexOfMapISmul]
  rfl

/-- The actual complex tangent frame is jointly continuous in the bundle
topology through both compactified strip ends. -/
theorem continuous_complexTangentFrame_totalSpace :
    Continuous (fun z : Square × (D → ℂ) ↦
      (⟨u z.1, complexTangentFrame T e he z.1 z.2⟩ :
        (sphereProductComplexTangentCore D).TotalSpace)) := by
  let g : C(Square × (D → ℂ), D → UnitSphere) :=
    ⟨fun z ↦ u z.1, u.continuous.comp continuous_fst⟩
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩ g
    (fun z ↦ complexTangentFrame T e he z.1 z.2)).2
  have hT := T.continuous_tangentFromModel_totalSpace.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  have hC := (potentialSphereCoordinates D).contMDiff.continuous_tangentMap (by simp)
  have h := (TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ)
    (D → OnePoint ℂ)).symm.continuous.comp (hC.comp hT)
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap,
    TangentBundle.restrictScalarsHomeomorph_symm_apply]
  apply congrArg (fun a : D → ℂ ↦
    (⟨potentialSphereCoordinates D (u z.1), a⟩ :
      (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ)).TotalSpace))
  rw [complexTangentFrame_apply, sphereProductComplexCoordinateFrame_apply]
  rfl

/-- The continuous nonzero frame induced on the actual squared determinant
line over the original sphere product. -/
def determinantSquareFrame :
    C(Square, (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace) :=
  squaredDeterminantFrame (sphereProductComplexTangentCore D) u
    (complexTangentFrame T e he) (continuous_complexTangentFrame_totalSpace T e he)

theorem determinantSquareFrame_proj (q : Square) :
    (determinantSquareFrame T e he q).proj = u q :=
  squaredDeterminantFrame_proj _ _ _ _ q

theorem determinantSquareFrame_ne_zero (q : Square) :
    (determinantSquareFrame T e he q).2 ≠ 0 :=
  squaredDeterminantFrameVector_ne_zero _ _ _ q

/-- Equal endpoint rotation matrices and equal physical points give equal
complex tangent frames in the common ambient core. -/
theorem complexTangentFrame_eq_of_matrixMap_eq {q r : Square}
    (hp : u q = u r) (hM : T.matrixMap q = T.matrixMap r) :
    complexTangentFrame T e he q = complexTangentFrame T e he r := by
  apply ContinuousLinearEquiv.ext
  funext x
  rw [complexTangentFrame_apply, complexTangentFrame_apply, ← hp]
  exact congrArg (sphereProductComplexCoordinateFrame D (u q))
    (T.tangentFromModel_eq_of_matrixMap_eq hM (e.symm x))

/-- The two actual complex frames agree after their literal geometric frame
comparison at a common physical point. -/
theorem complexTangentFrame_modelComparison
    {v : C(ChordInterval × ChordInterval, D → UnitSphere)} (S : StripProductTransport v)
    (f : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → ℂ))
    (hf : ∀ x, f (modelStructure (u := v) x) = Complex.I • f x)
    {q r : Square} (hp : u q = v r) (x : D → ℂ) :
    complexTangentFrame S f hf r (f (modelComparison T S q r (e.symm x))) =
      complexTangentFrame T e he q x := by
  rw [complexTangentFrame_apply, complexTangentFrame_apply, f.symm_apply_apply,
    tangentFromModel_modelComparison, ← hp]

/-- The determinant frame can be constructed from the strip itself, without
supplying a separate model-coordinate identification. -/
def canonicalDeterminantSquareFrame :
    C(Square, (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace) :=
  determinantSquareFrame T (stripModelComplexCoordinates u)
    (stripModelComplexCoordinates_intertwines u)

theorem canonicalDeterminantSquareFrame_proj (q : Square) :
    (canonicalDeterminantSquareFrame T q).proj = u q :=
  determinantSquareFrame_proj _ _ _ q

theorem canonicalDeterminantSquareFrame_ne_zero (q : Square) :
    (canonicalDeterminantSquareFrame T q).2 ≠ 0 :=
  determinantSquareFrame_ne_zero _ _ _ q

end StripProductTransport

end Floer.V4

end JainFirst
