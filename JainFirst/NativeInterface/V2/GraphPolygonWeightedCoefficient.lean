module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! Exact weighting of the native graph residual when the local window preserves its frozen value. -/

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
local notation "Principal" => graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Coeff" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Window" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ

private theorem weightedCoefficients_exact {U V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) (C : ℝ →L[ℝ] V) (u : U) (ρ χ : ℝ) (v : V)
    (hEq : L u + C 1 = v) (hCut : χ • C 1 = C 1) :
    L (ρ • u) + C (ρ * χ) = ρ • v := by
  have hC (t : ℝ) : C t = t • C 1 := by
    simpa only [smul_eq_mul,mul_one] using C.map_smul t (1 : ℝ)
  rw [L.map_smul,hC (ρ*χ),mul_smul,hCut,← smul_add,hEq]

/-- The finite coefficients applied to the original weighted jet and the
single weighted window give the exact framed native polygon residual. -/
theorem graphPolygonResidualCoefficients_weighted_eq_native_of_frozenSupport
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {U : Set Base} {r : ℝ} (hr : 0 < r) (hG : U ×ˢ ball (0 : Fibre) r ⊆ (Guard))
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {ξ : ℂ → Fibre}
    (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface) {w : ℂ} (hw : w ∈ openDisc)
    (hq : graphPolygonResidualInput hn d₀ δ A p w (ξ w) ∈ U ×ˢ ball 0 r)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,ξ w)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (w,v)) (ξ w))
    (χ : ℝ) (hχ : let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
      χ • (Frozen) (q.1,0) = (Frozen) (q.1,0)) :
    let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
    let Qp := (Geom).polygonData n X ((Mₐ).domain p)
    let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A p ξ
    (Coeff) q (weightedJet (Sₐ) d₀.val ξ w) + (Window) q ((Sₐ).weight w * χ) =
      (Sₐ).weight w • e.symm (cylindricalPolygonResidual (Sₐ) d₀.val Qp ((Mₐ).discTransport p) N w : Fibre) := by
  dsimp only
  let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
  let j := (ξ w,fderivWithin ℝ ξ d₀.val.surface w ((Sₐ).first w),fderivWithin ℝ ξ d₀.val.surface w ((Sₐ).second w))
  change χ • (Frozen) (q.1,0) = (Frozen) (q.1,0) at hχ
  have hOne : (Window) q 1 = (Frozen) (q.1,0) := by
    simp only [graphPolygonResidualWindowCoefficient,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,one_smul]
  have hWindowEq : χ • (Window) q 1 = (Window) q 1 := by rw [hOne,hχ]
  have hEq : (Coeff) q j + (Window) q 1 = (Principal) q j + (Frozen) q :=
    graphPolygonResidualCoefficients_apply G φ labels (u 0) hn d₀ δ P X J hJ hr hG hq j.2.1 j.2.2
  have hPhysical := graphPolygonResidualInput_eq_native G φ labels hn d₀ δ A P J hJ degree X hu hp hξ hw e he
  dsimp only at hPhysical
  change (Coeff) q ((Sₐ).weight w • j) + (Window) q ((Sₐ).weight w * χ) = _
  exact weightedCoefficients_exact ((Coeff) q) ((Window) q) j ((Sₐ).weight w) (χ) _
    (hEq.trans hPhysical.symm) hWindowEq

end JainFirst.NativeInterface.V2
