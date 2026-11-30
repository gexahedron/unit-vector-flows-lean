module

public import JainFirst.NativeInterface.PolygonCylindricalResidual
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.PolygonResidualFrame
import all JainFirst.NativeInterface.PolygonCylindricalResidual

/-! The native polygon equation in the common target model depends only on the map germ. -/

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n}

theorem polygonResidualAlong_eq_of_eventuallyEq (Q : Perturbation (form := form) e)
    {f g : ℂ → M} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (a : ℂ) :
    (Q.residualAlong f z a : E) = (Q.residualAlong g z a : E) := by
  have hD : (mfderiv 𝓘(ℝ,ℂ) I f z : ℂ →L[ℝ] E) =
      (mfderiv 𝓘(ℝ,ℂ) I g z : ℂ →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun (h.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := I)) v
  let DQ (x : M) (Dv : ℂ →L[ℝ] E) (v : ℂ) : E :=
    let H₁ : E := form.hamiltonianVectorField (Q.hamiltonianReal z) x
    let H₂ : E := form.hamiltonianVectorField (Q.hamiltonianImag z) x
    Dv v - v.re • H₁ - v.im • H₂
  let RQ (x : M) (Dv : ℂ →L[ℝ] E) : E :=
    let J : E →L[ℝ] E := (Q.complexStructure z).toEndomorphism x
    DQ x Dv (Complex.I * a) - J (DQ x Dv a)
  change RQ (f z) (mfderiv 𝓘(ℝ,ℂ) I f z) = RQ (g z) (mfderiv 𝓘(ℝ,ℂ) I g z)
  exact congrArg₂ RQ h.self_of_nhds hD

theorem cylindricalPolygonResidual_eq_of_eventuallyEq (S : SobolevData)
    (Q : Perturbation (form := form) e) (τ : ℂ → ℂ) {f g : ℂ → M} {w : ℂ}
    (h : f =ᶠ[𝓝 (τ w)] g) :
    (cylindricalPolygonResidual S d Q τ f w : E) = (cylindricalPolygonResidual S d Q τ g w : E) :=
  polygonResidualAlong_eq_of_eventuallyEq Q h (polygonSourceDirection S d τ w)

end JainFirst.NativeInterface
