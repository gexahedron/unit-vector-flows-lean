module

public import JainFirst.NativeInterface.V2.GraphPolygonWeightedResidual
public import JainFirst.NativeInterface.V2.GraphPolygonSeedWeightedReadback
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! The two weighted coefficients give the very same native graph-polygon
equation at each smooth point for the shared affine Hamiltonian parameter. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 950000
set_option maxRecDepth 2000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Y →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Guard" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "HC" => graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ

local notation "Tube" => A.tube G φ labels
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "hκ'" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "SeedGeom" param:max => blockSeedParameterGeometry (fun j a z y ↦ κ j z y a) (hκ') (Geom) param

/-- Pointwise physical readback of the full weighted affine residual on the
old weighted first jet and window, in the actual true vertical frame. -/
theorem graphPolygonAffineWeightedResidual_eq_native
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {U : Set Base} {r : ℝ} (hr : 0 < r) (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Guard))
    {V₀ : Set B} (hV₀ : IsOpen V₀) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ a ∈ V₀, ∀ w ∈ d₀.val.surface, w ∉ K → ∀ x : D → UnitSphere, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((Src).domain a) ((Src).discTransport a w) x v = 0)
    (hAmbient : ∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
      ((V₀ ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    {a : B} (ha : a ∈ (Src).transportParameters) (ha₀ : a ∈ V₀)
    {ξ : ℂ → Fibre} (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface)
    {w : ℂ} (hw : w ∈ openDisc)
    (hq : graphPolygonResidualInput hn d₀ δ A a w (ξ w) ∈ U ×ˢ ball 0 r)
    (e : Fibre ≃L[ℝ] Fibre)
    (he : e.toContinuousLinearMap =
      (mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y : Fibre ↦ (Tube) (w,y)) (ξ w) : Fibre →L[ℝ] Fibre))
    (χ : ℂ → ℝ) (hχ : EqOn χ 1 K)
    (hKeep : χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w =
      harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w) (param : Y) :
    let q := graphPolygonResidualInput hn d₀ δ A a w (ξ w)
    let τ := (Src).discTransport a
    let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A a ξ
    let Q := (SeedGeom param).polygonData n X ((Src).domain a)
    let target : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q τ N w
    let main : Fibre := (LC) q (weightedJet (Sₐ) d₀.val ξ w)
    let window : Fibre := (WC) q ((Sₐ).weight w * χ w)
    let seed : Fibre := (HC) q param ((Sₐ).weight w * χ w)
    main + window + seed = (Sₐ).weight w • e.symm target := by
  dsimp only
  let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A a ξ
  let eT : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,ξ w)) := e
  have heT : eT.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y : Fibre ↦ (Tube) (w,y)) (ξ w) := he
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have h₀ := graphPolygonResidualCoefficients_weighted_eq_native G φ labels hn d₀ δ A P J hJ degree X
    hu hr hGuard ha hξ hw hq eT heT χ hKeep
  have hN := graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ A ha ξ hwS
  have hTG : (A.features w,ξ w) ∈ graphPolygonAmbientCoefficientGuard G φ labels (u 0) :=
    (hGuard hq).2
  have h₁ := graphPolygonSeedParameterCoefficient_weighted_difference G φ labels hn d₀ δ A P J hJ degree X
    κ hκ hV₀ hK hOff hAmbient χ hχ ha₀ ha hwS (ξ w) hTG eT heT N hN param
  let q := graphPolygonResidualInput hn d₀ δ A a w (ξ w)
  let τ := (Src).discTransport a
  let Q₀ := (Geom).polygonData n X ((Src).domain a)
  let Q₁ := (SeedGeom param).polygonData n X ((Src).domain a)
  let z₀ : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q₀ τ N w
  let z₁ : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q₁ τ N w
  let f₀ : Fibre := e.symm z₀
  let f₁ : Fibre := e.symm z₁
  let main : Fibre := (LC) q (weightedJet (Sₐ) d₀.val ξ w)
  let window : Fibre := (WC) q ((Sₐ).weight w * χ w)
  let seed : Fibre := (HC) q param ((Sₐ).weight w * χ w)
  have hBase : main + window = (Sₐ).weight w • f₀ := h₀
  have hSeed : seed = (Sₐ).weight w • (f₁ - f₀) := h₁
  change main + window + seed = (Sₐ).weight w • f₁
  rw [hBase,hSeed,← smul_add,← add_sub_assoc,add_sub_cancel_left]

end JainFirst.NativeInterface.V2
