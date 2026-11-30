module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
public import JainFirst.NativeInterface.V2.BlockPolygonResidualWindow
public import JainFirst.NativeInterface.V2.GraphPolygonFrozenReferenceEquation
public import JainFirst.NativeInterface.V2.GraphPolygonWeightedCoefficient
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! The exact physical polygon residual with the original weight and the compact window. -/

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
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Base" => ((B × ℂ) × (Z × (Z × Z)))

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
local notation "Guard" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "Frozen" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Coeff" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Window" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Zeroth" => harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u

/-- At zero displacement the frozen vector is the genuine reference
residual passed through an actual real linear map. -/
theorem graphPolygonResidualFrozen_zero_linear
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ openDisc) :
    ∃ L₀ : Fibre →L[ℝ] Fibre,
      (Frozen) (graphPolygonResidualInput hn d₀ δ A p w 0) = L₀ ((Zeroth) p w) := by
  obtain ⟨r,_,hr,_,_,e,hDeriv,_⟩ := A.exists_tube_radius G φ labels
  have h0 : (0 : Fibre) ∈ ball 0 r := mem_ball_self hr
  let e₀ : Fibre ≃L[ℝ] Fibre := e w 0 h0
  have he₀ : e₀.toContinuousLinearMap =
      (mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (w,v)) (0 : Fibre) : Fibre →L[ℝ] Fibre) :=
    hDeriv w 0 h0
  refine ⟨e₀.symm.toContinuousLinearMap, ?_⟩
  exact graphPolygonResidualFrozen_zero_eq_reference G φ labels hn d₀ δ A P J hJ degree X
    hu hp hw e₀ he₀

/-- The finite coefficients applied to the original weighted jet and the
single weighted window give the exact framed native polygon residual. -/
theorem graphPolygonResidualCoefficients_weighted_eq_native
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {U : Set Base} {r : ℝ} (hr : 0 < r) (hG : U ×ˢ ball (0 : Fibre) r ⊆ (Guard))
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {ξ : ℂ → Fibre}
    (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface) {w : ℂ} (hw : w ∈ openDisc)
    (hq : graphPolygonResidualInput hn d₀ δ A p w (ξ w) ∈ U ×ˢ ball 0 r)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,ξ w)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (w,v)) (ξ w))
    (χ : ℂ → ℝ) (hχ : χ w • (Zeroth) p w = (Zeroth) p w) :
    let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
    let Qp := (Geom).polygonData n X ((Mₐ).domain p)
    let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A p ξ
    (Coeff) q (weightedJet (Sₐ) d₀.val ξ w) + (Window) q ((Sₐ).weight w * χ w) =
      (Sₐ).weight w • e.symm (cylindricalPolygonResidual (Sₐ) d₀.val Qp ((Mₐ).discTransport p) N w : Fibre) := by
  dsimp only
  let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
  let q₀ := graphPolygonResidualInput hn d₀ δ A p w 0
  let R₀ := (Zeroth) p w
  have hq₀ : (q.1,(0 : Fibre)) = q₀ := rfl
  obtain ⟨F₀,hBase₀⟩ := graphPolygonResidualFrozen_zero_linear
    G φ labels hn d₀ δ A P J hJ degree X hu hp hw
  have hBase : (Frozen) (q.1,0) = F₀ R₀ := (congrArg (Frozen) hq₀).trans hBase₀
  have hWin : χ w • (Frozen) (q.1,0) = (Frozen) (q.1,0) := by
    calc
      χ w • (Frozen) (q.1,0) = χ w • F₀ R₀ := congrArg (χ w • ·) hBase
      _ = F₀ (χ w • R₀) := (F₀.map_smul (χ w) R₀).symm
      _ = F₀ R₀ := congrArg (fun v : Fibre ↦ F₀ v) (hχ : χ w • R₀ = R₀)
      _ = (Frozen) (q.1,0) := hBase.symm
  exact graphPolygonResidualCoefficients_weighted_eq_native_of_frozenSupport G φ labels hn d₀ δ A P J hJ degree X
    hu hr hG hp hξ hw hq e he (χ w) hWin

end JainFirst.NativeInterface.V2
