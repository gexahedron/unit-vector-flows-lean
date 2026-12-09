module

public import JainFirst.Pairwise.MixedStageCobordismRelativeFrameReadout
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore

/-!
# The complex determinant frame of the physical zero-H strip

The forward real centre frame is the one used by the native weighted tube.
An identification of its round model complex structure turns it into a
complex frame in the literal common ambient atlas, without replacing the
physical centre differential or changing either boundary label.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable (D : Type) [Fintype D]

local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "Fₘ" => (F₃ × (D → ℂ))
local notation "Xₘ" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Yₘ" => ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ))
local notation "Iₘ" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Iₓ" => 𝓘(ℝ, Fₘ)
local notation "coords" => mixedStageCobordismRelativeComplexCoordinates D
local notation "Core" => mixedStageCobordismRelativeComplexCore D

local instance mixedStageCobordismRelativeComplexFrameChartedSpaceInst : ChartedSpace Fₘ Yₘ :=
  prodChartedSpace F₃ (ℂ × RiemannSphereProduct) (D → ℂ) (D → OnePoint ℂ)

local instance mixedStageCobordismRelativeComplexFrameManifoldInst : IsManifold (𝓘(ℂ, Fₘ)) ∞ Yₘ := by
  rw [modelWithCornersSelf_prod (E := F₃) (F := D → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, F₃)) (I' := 𝓘(ℂ, D → ℂ))
    (ℂ × RiemannSphereProduct) (D → OnePoint ℂ)

/-- The transfer to the common physical complex-coordinate chart, on the true
tangent space at the given original point. -/
@[expose] def mixedStageCobordismRelativeComplexCoordinateFrame (p : Xₘ) :
    TangentSpace Iₘ p ≃L[ℝ] Fₘ :=
  ((coords).mfderivToContinuousLinearEquiv (by simp) p).trans
    (tangentSpaceCastModel Iₓ (coords p))

theorem mixedStageCobordismRelativeComplexCoordinateFrame_apply (p : Xₘ)
    (x : TangentSpace Iₘ p) :
    mixedStageCobordismRelativeComplexCoordinateFrame D p x =
      (mfderiv Iₘ Iₓ coords p x : Fₘ) := by
  change (coords).mfderivToContinuousLinearEquiv (by simp) p x = _
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe (coords) (by simp)) x

/-- The actual centre frame, read in the native complex atlas with the given
fixed coordinates on its real model. -/
@[expose] def mixedStageCobordismRelativeCentreReadout {u : C(Square, Xₘ)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : Rₘ ≃L[ℝ] Fₘ) (q : Square) : Fₘ ≃L[ℝ] Fₘ := by
  let L : Rₘ ≃L[ℝ] TangentSpace Iₘ (u q) := F.frame q
  exact e.symm.trans (L.trans (mixedStageCobordismRelativeComplexCoordinateFrame D (u q)))

/-- The selected fixed model coordinates identify the round complex structure
of the native centre frame. This tests that actual derivative, not a phase
or an index. -/
@[expose] def mixedStageCobordismRelativeRoundReadout {u : C(Square, Xₘ)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : Rₘ ≃L[ℝ] Fₘ) : Prop :=
  ∀ (q : Square) (x : Fₘ),
    mixedStageCobordismRelativeCentreReadout D F e q (Complex.I • x) =
      Complex.I • (mixedStageCobordismRelativeCentreReadout D F e q x : Fₘ)

private def cobordismRoundComplexEquiv
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (e : V ≃L[ℝ] V) (h : ∀ x : V, e (Complex.I • x) = Complex.I • e x) :
    V ≃L[ℂ] V :=
  (LinearEquiv.ofBijective (LinearMap.complexOfMapISmul e.toLinearMap h)
    (by
      rw [LinearMap.coe_complexOfMapISmul]
      change Function.Bijective (fun x : V ↦ e x)
      exact e.bijective)).toContinuousLinearEquiv

private theorem cobordismRoundComplexEquiv_apply
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (e : V ≃L[ℝ] V) (h : ∀ x : V, e (Complex.I • x) = Complex.I • e x) (x : V) :
    cobordismRoundComplexEquiv e h x = e x := by
  change (LinearMap.complexOfMapISmul e.toLinearMap h) x = _
  rw [LinearMap.coe_complexOfMapISmul]
  rfl

/-- The physical weighted centre frame, with its round complex model identified. -/
def mixedStageCobordismRelativeComplexFrame {u : C(Square, Xₘ)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : Rₘ ≃L[ℝ] Fₘ) (he : mixedStageCobordismRelativeRoundReadout D F e)
    (q : Square) : Fₘ ≃L[ℂ] Fₘ := by
  let L : Fₘ ≃L[ℝ] Fₘ := mixedStageCobordismRelativeCentreReadout D F e q
  exact cobordismRoundComplexEquiv L (he q)

theorem mixedStageCobordismRelativeComplexFrame_apply {u : C(Square, Xₘ)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : Rₘ ≃L[ℝ] Fₘ) (he : mixedStageCobordismRelativeRoundReadout D F e)
    (q : Square) (x : Fₘ) :
    mixedStageCobordismRelativeComplexFrame D (u := u) F e he q x =
      mixedStageCobordismRelativeComplexCoordinateFrame D (u q) (F.frame q (e.symm x)) := by
  change cobordismRoundComplexEquiv
    (mixedStageCobordismRelativeCentreReadout D (u := u) F e q) (he q) x = _
  exact cobordismRoundComplexEquiv_apply (mixedStageCobordismRelativeCentreReadout D (u := u) F e q)
    (he q) x

/-- This actual centre readout is continuous in the native complex tangent
bundle including the entire closed input and output chord faces. -/
theorem continuous_mixedStageCobordismRelativeComplexFrame {u : C(Square, Xₘ)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : Rₘ ≃L[ℝ] Fₘ) (he : mixedStageCobordismRelativeRoundReadout D F e) :
    Continuous (fun z : Square × Fₘ ↦
      (⟨u z.1, mixedStageCobordismRelativeComplexFrame D F e he z.1 z.2⟩ : (Core).TotalSpace)) := by
  unfold mixedStageCobordismRelativeComplexCore
  let g : C(Square × Fₘ, Xₘ) := ⟨fun z ↦ u z.1, u.continuous.comp continuous_fst⟩
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, Fₘ) Yₘ)
    ⟨coords, (coords).continuous⟩ g
    (fun z ↦ mixedStageCobordismRelativeComplexFrame D F e he z.1 z.2)).2
  have hT := (continuous_mixedStageCobordismRelativeAmbientFrame
    (cobordismFixedBoundary_fullAmbientInclusion D) u F).comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  have hC := (coords).contMDiff.continuous_tangentMap (by simp)
  have hc := (TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) Yₘ).symm.continuous.comp (hC.comp hT)
  refine hc.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap, TangentBundle.restrictScalarsHomeomorph_symm_apply]
  apply congrArg (fun x : Fₘ ↦
    (⟨coords (u z.1), x⟩ : (tangentBundleCore 𝓘(ℂ, Fₘ) Yₘ).TotalSpace))
  rw [mixedStageCobordismRelativeComplexFrame_apply, mixedStageCobordismRelativeComplexCoordinateFrame_apply]
  rfl

/-- The exact quantitative ambient face certificate controls this same
complex frame on a whole constant physical chord face. -/
theorem mixedStageCobordismRelativeComplexFrame_eq_of_matrix_eq {u : C(Square, Xₘ)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : Rₘ ≃L[ℝ] Fₘ) (he : mixedStageCobordismRelativeRoundReadout D F e)
    {q r : Square} (hp : u q = u r) (hM : F.matrix q = F.matrix r) :
    mixedStageCobordismRelativeComplexFrame D F e he q =
      mixedStageCobordismRelativeComplexFrame D F e he r := by
  apply ContinuousLinearEquiv.ext
  funext x
  rw [mixedStageCobordismRelativeComplexFrame_apply, mixedStageCobordismRelativeComplexFrame_apply]
  have h := mixedStageCobordismRelativeFrame_eq_of_matrix_eq
    (cobordismFixedBoundary_fullAmbientInclusion D) u F hp hM (e.symm x)
  change mixedStageCobordismRelativeComplexCoordinateFrame D (u q) (F.frame q (e.symm x)) =
    mixedStageCobordismRelativeComplexCoordinateFrame D (u r) (F.frame r (e.symm x))
  rw [show (F.frame q (e.symm x) : Rₘ) = F.frame r (e.symm x) from h, hp]

end JainFirst.Pairwise
