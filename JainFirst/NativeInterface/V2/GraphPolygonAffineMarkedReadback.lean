module

public import JainFirst.NativeInterface.V2.GraphPolygonAffineCoreReadback
public import JainFirst.NativeInterface.V2.GraphPolygonCenteredSectionValues
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! Original native affine section values at the actual marked graph polygon center. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 4700000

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
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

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
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "HC" => graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read

local notation "Tube" => A.tube G φ labels
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "hκ'" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "SeedGeom" param:max => blockSeedParameterGeometry (fun j a z y ↦ κ j z y a) (hκ') (Geom) param
local notation "FiniteRegion" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

/-- The same jointly assembled affine section takes its literal native
weighted value at the prescribed chart center for every seed parameter. -/
theorem graphPolygonAffineSection_marked_readback
    (hTube : T.tube = (Tube))
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω))
    {V₀ : Set B} (hV₀ : IsOpen V₀) (hCenterV : (Center) ∈ V₀) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ a ∈ V₀, ∀ w ∈ d₀.val.surface, w ∉ K → ∀ x : D → UnitSphere, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((Src).domain a) ((Src).discTransport a w) x v = 0)
    (hAmbient : ∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
      ((V₀ ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    (window : Lp ℝ p (μ)) (χ : ℂ → ℝ) (hχ : EqOn χ 1 K)
    (hWindow : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val)
    (hCenter : (0,Center) ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteRegion U r))
    (hKeep : ∀ w ∈ openDisc, χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u (Center) w =
      harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u (Center) w)
    (h₀ : ContinuousOn ((LC) ∘ (reassoc)) (FiniteRegion U r))
    (h₁ : ContinuousOn ((WC) ∘ (reassoc)) (FiniteRegion U r))
    (hH : ContinuousOn ((HC) ∘ (reassoc)) (FiniteRegion U r)) :
    let base := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteRegion U r) h₀ h₁
    let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH base
    ∀ param, sectionMap (param,(0,Center)) =ᵐ[(Sₐ).measure] fun w ↦ T.weightedFrame 0 u w
      (((SeedGeom param).polygonData n X d₀.val).residualAlong u w ((Sₐ).first w)) := by
  dsimp only
  let base := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
    ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteRegion U r) h₀ h₁
  let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH base
  let u₀ : (W) × B := (0,Center)
  let data (param : Y) := (SeedGeom param)
  apply graphPolygonCenteredSectionValues_ae G φ labels hn d₀ δ A data X T
    (fun param ↦ sectionMap (param,u₀))
  intro param
  exact graphPolygonAffineSection_core_readback G φ labels hn d₀ δ A P J hJ degree X κ hκ T
    hTube hu j hJet hr hrT hGuard hV₀ hK hOff hAmbient window χ hχ hWindow u₀ hCenter
    (harmonicNormalizedSource_center_mem hn d₀) hCenterV hKeep h₀ h₁ hH
    (fun _ ↦ (0 : Fibre)) contDiffOn_const (polygonW1p_zero_rawJet (Sₐ) F) param

end JainFirst.NativeInterface.V2
