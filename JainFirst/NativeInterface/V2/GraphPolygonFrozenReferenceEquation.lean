module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
public import JainFirst.NativeInterface.V2.BlockPolygonResidualWindow
public import JainFirst.NativeInterface.V2.PolygonResidualGerm
public import JainFirst.NativeInterface.V2.GraphPolygonTransportedZeroMap
public import JainFirst.NativeInterface.V2.GraphPolygonFrozenPhysicalEquation
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.BlockPolygonResidualWindow
import all JainFirst.NativeInterface.PolygonCylindricalResidual

/-! The exact frozen coefficient is the transported native reference residual. -/

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "B" => (Fin (n-2) → ℝ)

variable (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ) {u : ℂ → Dart E → UnitSphere}
  (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n+1) → O)

local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Tube" => A.tube G φ labels
local notation "Frozen" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Zeroth" => harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u

private theorem graphPolygonResidualInput_constant_eq_native_model
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ openDisc)
    (v : Fibre) (e : Fibre ≃L[ℝ] Fibre)
    (he : e.toContinuousLinearMap = (mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v : Fibre →L[ℝ] Fibre)) :
    e.symm (cylindricalPolygonResidual (Sₐ) d₀.val ((Geom).polygonData n X ((Mₐ).domain p))
      ((Mₐ).discTransport p) (graphPolygonTransportedTubeMap G φ labels hn d₀ A p (fun _ ↦ v)) w : Fibre) =
      (Frozen) (graphPolygonResidualInput hn d₀ δ A p w v) := by
  let e' : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)) := e
  have he' : e'.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v := he
  exact graphPolygonResidualInput_constant_eq_native G φ labels hn d₀ δ A P J hJ degree X hu hp hw v e' he'

/-- At zero displacement the coefficient is the domain-only residual in the
actual centre frame. -/
theorem graphPolygonResidualFrozen_zero_eq_reference
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ openDisc)
    (e : Fibre ≃L[ℝ] Fibre)
    (he : e.toContinuousLinearMap = (mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (w,v)) (0 : Fibre) : Fibre →L[ℝ] Fibre)) :
    (Frozen) (graphPolygonResidualInput hn d₀ δ A p w 0) = e.symm ((Zeroth) p w) := by
  let τ := (Mₐ).discTransport p
  let σ := (Mₐ).discTransportInverse p
  let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A p (fun _ ↦ 0)
  let Qp := (Geom).polygonData n X ((Mₐ).domain p)
  have hN : N =ᶠ[𝓝 (τ w)] u ∘ σ :=
    graphPolygonTransportedTubeMap_zero_germ G φ labels hn d₀ A hp hw
  have hCR : (cylindricalPolygonResidual (Sₐ) d₀.val Qp τ N w : Fibre) = (Zeroth) p w :=
    cylindricalPolygonResidual_eq_of_eventuallyEq (I := Iₛ) (d := d₀.val) (Sₐ) Qp τ hN
  let F : Fibre ≃L[ℝ] Fibre := e.symm
  let q := graphPolygonResidualInput hn d₀ δ A p w 0
  have hNative : F (cylindricalPolygonResidual (Sₐ) d₀.val Qp τ N w : Fibre) = (Frozen) q :=
    graphPolygonResidualInput_constant_eq_native_model G φ labels hn d₀ δ A P J hJ degree X
      hu hp hw (0 : Fibre) e he
  exact hNative.symm.trans (congrArg (fun v : Fibre ↦ F v) hCR)

end JainFirst.NativeInterface.V2
