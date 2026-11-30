module

public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
import all JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual

/-! The exact centred principal coefficient is compatible with the
same fixed form for which all polygon trace planes are Lagrangian. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n+1) → O)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "S" => harmonicNormalizedSource hn d₀
local notation "Tube" => A.tube G φ labels
local notation "Base" => blockFloerGeometry (L := L) P J hJ degree
local notation "Jfr" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ

include degree in
theorem graphPolygonResidualComplex_zero_compatible
    {p : B} (hp : p ∈ (S).transportParameters) {w : ℂ} (hw : w ∈ d₀.val.surface)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,0)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (w,v)) 0) :
    ∃ C : AlmostComplexStructure Fibre,
      (GraphPolygonReferenceField.modelSymplecticForm u).Compatible C ∧
        C.toLinearMap.toContinuousLinearMap = (Jfr) (graphPolygonResidualInput hn d₀ δ A p w 0) := by
  let x := (Tube) (w,0)
  let z := (S).discTransport p w
  let Q := (Base).polygonData n X ((S).domain p)
  let C := (Q.complexStructure z).almostComplexStructureAt x
  let Ω := (sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt x
  have hz : z ∈ ((S).domain p).surface := (harmonicNormalizedSource_transport_realized hn d₀ hp).1.1 hw
  have hComp : Ω.Compatible C := (Q.compatible z hz).compatibleAt x
  have hΩ : Ω.transport e.symm.toLinearEquiv = GraphPolygonReferenceField.modelSymplecticForm u := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext₂
    intro v k
    change (Ω.transport e.symm.toLinearEquiv) v k = _
    rw [SymplecticForm.transport_apply,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    exact A.verticalZero_eval₂ G φ labels w v k e he
  refine ⟨C.transport e.symm.toLinearEquiv,hΩ ▸ hComp.transport e.symm.toLinearEquiv,?_⟩
  have hf : (Jfr) (graphPolygonResidualInput hn d₀ δ A p w 0) =
      e.symm.toContinuousLinearMap.comp (((Q.complexStructure z).toEndomorphism x).comp e.toContinuousLinearMap) :=
    (graphPolygonResidualInput_frame_eq_native G φ labels hn d₀ δ A P J hJ degree X hp hw 0 e he).2.2
  rw [hf]
  apply ContinuousLinearMap.ext
  intro v
  change (C.transport e.symm.toLinearEquiv) v = e.symm ((Q.complexStructure z).toEndomorphism x (e v))
  rw [AlmostComplexStructure.transport_apply]
  change e.symm (C (e v)) = e.symm ((Q.complexStructure z).toEndomorphism x (e v))
  exact congrArg e.symm ((Q.complexStructure z).almostComplexStructureAt_apply x (e v))

end JainFirst.NativeInterface.V2
