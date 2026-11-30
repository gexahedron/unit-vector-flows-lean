module

public import JainFirst.NativeInterface.V2.GraphPolygonAffineCoreReadback
public import JainFirst.NativeInterface.V2.GraphPolygonClosedAffineRegularity
public import JainFirst.NativeInterface.V2.GraphPolygonAffineSmoothZero
public import JainFirst.NativeInterface.V2.GraphPolygonAffineTubeRegion
public import JainFirst.NativeInterface.PolygonClassicalJet
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! Every zero of the true completed affine section satisfies the
pointwise polygon equation on the moved domain. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 4700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E O Y : Type} [Fintype V] [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  (hSide : ∀ i, MapsTo u (d₀.val.side i) (Floer.V2.decoratedLabels G (labels i)))
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Y →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ)
    (GraphPolygonReferenceField.planes G φ labels A hSide) 4)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "F" => GraphPolygonReferenceField.planes G φ labels A hSide
local notation "p" => (4 : ℝ≥0∞)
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

theorem graphPolygonAffineSection_zero_perturbedCR
    (hTube : T.tube = (Tube))
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (hPair : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω))
    {V₀ : Set B} (hV₀ : IsOpen V₀) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ a ∈ V₀, ∀ w ∈ d₀.val.surface, w ∉ K → ∀ x : D → UnitSphere, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((Src).domain a) ((Src).discTransport a w) x v = 0)
    (hAmbient : ∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
      ((V₀ ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    (window : Lp ℝ (p) (μ)) (χ : ℂ → ℝ) (hχ : EqOn χ 1 K) (hχC : ContDiff ℝ ∞ χ)
    (hWindow : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val)
    (b : (W) × B) (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val (p) F (bg j) (readV) (FiniteRegion U r))
    (hParam : b.2 ∈ (Src).transportParameters) (hParam₀ : b.2 ∈ V₀)
    (hKeep : ∀ w ∈ openDisc, χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u b.2 w =
      harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u b.2 w)
    (h₀ : ContinuousOn ((LC) ∘ (reassoc)) (FiniteRegion U r))
    (h₁ : ContinuousOn ((WC) ∘ (reassoc)) (FiniteRegion U r))
    (hH : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) (FiniteRegion U r))
    (param : Y) :
    let base := polygonSpatialSection (Sₐ) d₀.val (p) F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteRegion U r) h₀ h₁
    let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val (p) F (bg j) (readV) window hH.continuousOn base
    sectionMap (param,b) = 0 →
      ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
      PerturbedCR ((SeedGeom param).polygonData n X ((Src).domain b.2)) (T.map b.1 ∘ (Src).discTransportInverse b.2) := by
  dsimp only
  intro hZero
  let rev (q : Base × Fibre) : B × Feature := (q.1.1.1,((q.1.1.2,q.1.2),q.2))
  have hRev : ContDiff ℝ ∞ rev := by
    dsimp only [rev]
    fun_prop
  have hHC : ContDiffOn ℝ ∞ (HC) (U ×ˢ ball (0 : Fibre) r) :=
    hH.comp hRev.contDiffOn (fun _ h ↦ h)
  obtain ⟨_, hξ, _⟩ := graphPolygon_affineSection_zero_smooth_closed
    G φ labels hn d₀ δ A hSide P J hJ degree X T hTube hPair j hJet hU hr hrT hGuard window χ hχC hWindow
    b hb hParam h₀ h₁ hHC param hZero
  let ξ := T.valueAt b.1
  have hRaw := T.valueAt_rawJet_of_contDiffOn (harmonicPolygonSobolevData_valid d₀.val hn δ) b.1 hξ
  have hAE := graphPolygonAffineSection_core_readback G φ labels hn d₀ δ A P J hJ degree X κ hκ T
    hTube hu j hJet hr hrT hGuard hV₀ hK hOff hAmbient window χ hχ hWindow b hb hParam hParam₀ hKeep
    h₀ h₁ hH.continuousOn ξ hξ hRaw param
  dsimp only at hAE
  rw [hZero] at hAE
  have hR := (Lp.coeFn_zero (Fibre) (p) (Sₐ).measure).symm.trans hAE
  refine ⟨hξ,graphPolygonAffineSmoothZero_perturbedCR G φ labels hn d₀ δ A P J hJ degree X κ hκ T hTube hu
    hU hr hrT hGuard hV₀ hK hOff hAmbient hParam hParam₀ b.1 ξ hξ hRaw ?_ χ hχC.continuous.continuousOn hχ hKeep param ?_⟩
  · intro w hw
    exact graphPolygonResidualInput_valueAt_mem hn d₀ δ T A j hJet hb hw
  · filter_upwards [hR] with w hw
    exact hw.symm

end JainFirst.NativeInterface.V2
