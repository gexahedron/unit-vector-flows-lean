module

public import JainFirst.NativeInterface.V2.GraphPolygonAffinePointwiseReadback
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonValueTubeTrueFrame
public import JainFirst.NativeInterface.PolygonAffineRawReadback
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! Exact smooth-core readback of the actual completed affine graph polygon
equation for the same shared Banach Hamiltonian parameter. -/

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

theorem graphPolygonAffineSection_core_readback
    (hTube : T.tube = (Tube))
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω))
    {V₀ : Set B} (hV₀ : IsOpen V₀) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ a ∈ V₀, ∀ w ∈ d₀.val.surface, w ∉ K → ∀ x : D → UnitSphere, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((Src).domain a) ((Src).discTransport a w) x v = 0)
    (hAmbient : ∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
      ((V₀ ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    (window : Lp ℝ p (μ)) (χ : ℂ → ℝ) (hχ : EqOn χ 1 K)
    (hWindow : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val)
    (b : (W) × B) (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteRegion U r))
    (hParam : b.2 ∈ (Src).transportParameters) (hParam₀ : b.2 ∈ V₀)
    (hKeep : ∀ w ∈ openDisc, χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u b.2 w =
      harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u b.2 w)
    (h₀ : ContinuousOn ((LC) ∘ (reassoc)) (FiniteRegion U r))
    (h₁ : ContinuousOn ((WC) ∘ (reassoc)) (FiniteRegion U r))
    (hH : ContinuousOn ((HC) ∘ (reassoc)) (FiniteRegion U r))
    (ξ : ℂ → Fibre) (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface)
    (hRaw : (b.1.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₐ).measure] weightedJet (Sₐ) d₀.val ξ)
    (param : Y) :
    let B₀ := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteRegion U r) h₀ h₁
    let Q := (SeedGeom param).polygonData n X ((Src).domain b.2)
    let τ := (Src).discTransport b.2
    let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A b.2 ξ
    polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH B₀ (param,b) =ᵐ[(Sₐ).measure]
      fun w ↦ (Sₐ).weight w • T.frame b.1 w
        ((tangentSpaceCastModel Iₛ (T.map b.1 w)).symm
          (tangentSpaceCastModel Iₛ (N (τ w)) (cylindricalPolygonResidual (Sₐ) d₀.val Q τ N w))) := by
  let τ := (Src).discTransport b.2
  let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A b.2 ξ
  let Q := (SeedGeom param).polygonData n X ((Src).domain b.2)
  let B₀ := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
    ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteRegion U r) h₀ h₁
  apply polygonAffineParameterSection_ae_of_surface (Sₐ) d₀.val p F (bg j) (readV) window hH B₀ param b hb
  have hRestrict : (Sₐ).measure.restrict d₀.val.surface ≪ (Sₐ).measure :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hRawSub : (fun w : d₀.val.surface ↦ b.1.val w.val) =ᵐ[(μ)]
      fun w ↦ weightedJet (Sₐ) d₀.val ξ w.val :=
    (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 (hRestrict.ae_eq hRaw)
  have hOpenSub : ∀ᵐ w : d₀.val.surface ∂(μ), w.val ∈ openDisc := by
    have h := ae_mem_polygonOpenDisc (Sₐ)
    rw [← measure_restrict_polygonSurface (Sₐ) d₀.val] at h
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 h
  filter_upwards [polygonSpatialSection_surface_ae (Sₐ) d₀.val p F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) _ h₀ h₁ b hb,
    hRawSub,hWindow,hOpenSub] with w hB hRw hW hw
  let q := graphPolygonResidualInput hn d₀ δ A b.2 w.val (ξ w.val)
  have hFeature : (reassoc) (b.2,(bg j) w + (readV) b.1 w) = q := by
    rw [graphPolygonSectionBackground_apply,graphPolygonSectionRead_apply,Prod.mk_add_mk,add_zero,zero_add,
      hJet w,harmonicBlockSourceFeature_apply,T.read_realizes ξ b.1 hξ hRaw w]
    rfl
  have hq : q ∈ U ×ˢ ball (0 : Fibre) r := by
    rw [← hFeature,← relativeJetFeatures_apply]
    exact hb (subset_closure (mem_range_self w))
  have hv : ξ w.val ∈ ball (0 : Fibre) T.radius := ball_subset_ball hrT hq.2
  have hx : T.valueAt b.1 w.val = ξ w.val := by
    rw [T.valueAt_eq w.property,T.read_realizes ξ b.1 hξ hRaw w]
  obtain ⟨e,he,hFrame⟩ := T.exists_trueFrame_of_tube_eq hTube b.1 w.val hx hv
  let e₀ : Fibre ≃L[ℝ] Fibre := e
  have he₀ : e₀.toContinuousLinearMap =
      (mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y : Fibre ↦ (Tube) (w.val,y)) (ξ w.val) : Fibre →L[ℝ] Fibre) := he
  have hPoint := graphPolygonAffineWeightedResidual_eq_native G φ labels hn d₀ δ A P J hJ degree X κ hκ
    hu hr hGuard hV₀ hK hOff hAmbient hParam hParam₀ hξ hw hq e₀ he₀ χ hχ (hKeep w.val hw) param
  rw [hB,hRw,hW]
  change (LC) ((reassoc) _) (weightedJet (Sₐ) d₀.val ξ w.val) +
      (WC) ((reassoc) _) ((Sₐ).weight w.val * χ w.val) +
      (HC) ((reassoc) _) param ((Sₐ).weight w.val * χ w.val) = _
  rw [hFeature]
  refine hPoint.trans ?_
  exact congrArg ((Sₐ).weight w.val • ·)
    (hFrame (tangentSpaceCastModel Iₛ (N (τ w.val))
      (cylindricalPolygonResidual (Sₐ) d₀.val Q τ N w.val)))

end JainFirst.NativeInterface.V2
