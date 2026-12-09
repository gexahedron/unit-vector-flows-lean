module

public import JainFirst.NativeInterface.V2.GraphPolygonSeedCoefficient
public import JainFirst.Floer.PolygonHamiltonianAffineResidual
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.NativeInterface.PolygonCylindricalResidual

/-! The original weighted parameter term is the exact difference between
the seeded and base physical residuals in the same target tube frame. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2750000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

variable {u : ℂ → Dart E → UnitSphere} (T : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)}
  (pair : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2)
  (X : Fin (n+1) → O)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Y →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "B" => (Fin (n-2) → ℝ)
local notation "A" => harmonicNormalizedSource hn d₀
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ

local notation "H" t:max => harmonicBlockSeedAmbientSlot hn d₀ δ κ t
local notation "Tube" => T.tube G φ labels
local notation "Q₀" => blockFloerGeometry (L := L) pair J hJ degree
local notation "hκ'" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ

theorem graphPolygonSeedParameterCoefficient_weighted_difference
    {U : Set B} (hU : IsOpen U) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ p ∈ U, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ x : P, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((A).domain p) ((A).discTransport p z) x v = 0)
    (hHC : ∀ t, ContDiffOn ℝ ∞ (H t)
      ((U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    (χ : ℂ → ℝ) (hχ : EqOn χ 1 K)
    {p : B} (hp : p ∈ U) (hpT : p ∈ (A).transportParameters)
    {w : ℂ} (hw : w ∈ d₀.val.surface)
    (v : Fibre) (hTube : (T.features w,v) ∈ graphPolygonAmbientCoefficientGuard G φ labels (u 0))
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun a ↦ (Tube) (w,a)) v)
    (q : ℂ → P) (hq : q ((A).discTransport p w) = (Tube) (w,v)) (param : Y) :
    let d := (A).domain p
    let τ := (A).discTransport p
    let Q := (Q₀).polygonData n X d
    let Q' := (blockSeedParameterGeometry (fun r a z y ↦ κ r z y a) (hκ') (Q₀) param).polygonData n X d
    graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ pair J hJ X κ
      (graphPolygonResidualInput hn d₀ δ T p w v) param ((Sₐ).weight w * χ w) =
      (Sₐ).weight w • (e.symm (cylindricalPolygonResidual (Sₐ) d₀.val Q' τ q w : Fibre) -
        e.symm (cylindricalPolygonResidual (Sₐ) d₀.val Q τ q w : Fibre)) := by
  dsimp only
  let d := (A).domain p
  let τ := (A).discTransport p
  let z := τ w
  let x := (Tube) (w,v)
  let Q := (Q₀).polygonData n X d
  let Q' := (blockSeedParameterGeometry (fun r a z y ↦ κ r z y a) (hκ') (Q₀) param).polygonData n X d
  let a := polygonSourceDirection (Sₐ) d₀.val τ w
  let Hseed (b : ℂ) (y : P) := blockSeedFamilyParameterCLM κ d z y b param
  have hfs (b : ℂ) (y : P) : Q'.hamiltonianForm z y b = Q.hamiltonianForm z y b + Hseed b y := by
    unfold Q' Q Hseed
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_form,add_apply,
      blockSeedFamilyParameterCLM_apply]
  have hJS : Q'.complexStructure z = Q.complexStructure z := by
    unfold Q' Q
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_structure]
  have hz : z ∈ d.surface := (harmonicNormalizedSource_transport_realized hn d₀ hpT).1.1 hw
  have hs := Q.residualAlong_eq_add_of_hamiltonianSlots Q' q hz a hJS Hseed hfs
  have hqd : q z = x := hq
  let physicalIncrement (y : P) : Fibre :=
    (Q.complexStructure z).toEndomorphism y ((σ).hamiltonianVectorField (Hseed a) y) -
      (σ).hamiltonianVectorField (Hseed (Complex.I*a)) y
  let R : Fibre := physicalIncrement x
  let nativeBefore : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q τ q w
  let nativeAfter : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q' τ q w
  have hRes : nativeAfter = nativeBefore + R := by
    let rawBefore : Fibre := Q.residualAlong q z a
    let rawAfter : Fibre := Q'.residualAlong q z a
    change rawAfter = rawBefore + R
    have hTrans : physicalIncrement (q z) = R := congrArg physicalIncrement hqd
    rw [← hTrans]
    exact hs.trans (add_sub_assoc _ _ _)
  have hKeep : χ w • e.symm R = e.symm R := by
    by_cases hh : w ∈ K
    · rw [show χ w = 1 from hχ hh,one_smul]
    · have hZ (b : ℂ) : Hseed b = fun _ ↦ 0 := by
        funext y
        unfold Hseed
        rw [hOff p hp w hw hh y b,zero_apply]
      have hR : R = 0 := by
        dsimp only [R,physicalIncrement]
        rw [hZ a, hZ (Complex.I*a), (σ).hamiltonianVectorField_const, Pi.zero_apply, map_zero, sub_zero]
      rw [hR,map_zero,smul_zero]
  have hEq := graphPolygonSeedParameterCoefficient_eq_native G φ labels hn d₀ δ pair J hJ X κ T degree
      hU hK hOff hHC hp hpT hw v hTube e he param
  change _ = (Sₐ).weight w • (e.symm nativeAfter - e.symm nativeBefore)
  rw [hEq, hRes, map_add, add_sub_cancel_left, ← smul_smul]
  exact congrArg ((Sₐ).weight w • ·) hKeep

end JainFirst.NativeInterface.V2
