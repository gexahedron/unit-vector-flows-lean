module

public import JainFirst.NativeInterface.V2.GraphPolygonAffinePointwiseReadback
public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.NativeInterface.PolygonWeightedZeroReadback
public import JainFirst.NativeInterface.PolygonAffineSmoothRaw
public import JainFirst.NativeInterface.PolygonValueTubeTransportComparison
public import JainFirst.NativeInterface.PolygonValueTubeTransportReadback
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel

/-! Native pointwise vanishing at a smooth graph-polygon zero with the
same actual affine data. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2200000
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
local notation "Guard" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "HC" => graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ

local notation "Tube" => A.tube G φ labels
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "hκ'" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "SeedGeom" param:max => blockSeedParameterGeometry (fun j a z y ↦ κ j z y a) (hκ') (Geom) param

/-- The actual affine weighted section at a smooth state has no exceptional
interior set of residual points. The equation is read on the moving disc
in the same physical Floer data. -/
theorem graphPolygonAffineSmoothZero_perturbedCR
    (hTube : T.tube = (Tube))
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Guard))
    {V₀ : Set B} (hV₀ : IsOpen V₀) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ a ∈ V₀, ∀ w ∈ d₀.val.surface, w ∉ K → ∀ x : D → UnitSphere, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((Src).domain a) ((Src).discTransport a w) x v = 0)
    (hAmbient : ∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
      ((V₀ ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    {a : B} (ha : a ∈ (Src).transportParameters) (ha₀ : a ∈ V₀)
    (v : PolygonW1p (Sₐ) d₀.val F p) (ξ : ℂ → Fibre)
    (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface)
    (hRaw : (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₐ).measure] weightedJet (Sₐ) d₀.val ξ)
    (hAt : ∀ w ∈ d₀.val.surface, graphPolygonResidualInput hn d₀ δ A a w (ξ w) ∈ U ×ˢ ball 0 r)
    (χ : ℂ → ℝ) (hχC : ContinuousOn χ d₀.val.surface) (hχ : EqOn χ 1 K)
    (hKeep : ∀ w ∈ openDisc, χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w =
      harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w) (param : Y)
    (hZero : ∀ᵐ w ∂(Sₐ).measure,
      let τ := (Src).discTransport a
      let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A a ξ
      let Q := (SeedGeom param).polygonData n X ((Src).domain a)
      (Sₐ).weight w • (T.frame v w : Fibre ≃L[ℝ] Fibre)
        (cylindricalPolygonResidual (Sₐ) d₀.val Q τ N w : Fibre) = 0) :
    PerturbedCR ((SeedGeom param).polygonData n X ((Src).domain a))
      (T.map v ∘ (Src).discTransportInverse a) := by
  let τ := (Src).discTransport a
  let σ := (Src).discTransportInverse a
  let M := T.map v ∘ σ
  let N := graphPolygonTransportedTubeMap G φ labels hn d₀ A a ξ
  let Q := (SeedGeom param).polygonData n X ((Src).domain a)
  let frame := T.transportedFrame v τ σ
  let q (w : ℂ) := graphPolygonResidualInput hn d₀ δ A a w (ξ w)
  let R (w : ℂ) := (LC) (q w) (weightedJet (Sₐ) d₀.val ξ w) +
    (WC) (q w) ((Sₐ).weight w * χ w) + (HC) (q w) param ((Sₐ).weight w * χ w)
  let QSet := (U ×ˢ ball (0 : Fibre) r) ∩ {z : Base × Fibre | z.1.1.1 ∈ V₀}
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  have hq : ContinuousOn q d₀.val.surface := by
    exact ((contDiffOn_graphPolygonResidualInput hn d₀ δ A a).comp
      (contDiffOn_id.prodMk hξ) (fun _ hw ↦ ⟨hw,mem_univ _⟩)).continuousOn
  have hqQ : MapsTo q d₀.val.surface QSet := fun w hw ↦ ⟨hAt w hw,ha₀⟩
  have hL := contDiffOn_graphPolygonResidualCoefficients G φ labels (u 0) hn d₀ δ P X J hJ hU hr hGuard
  have hH := contDiffOn_graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ hV₀ hAmbient
  have hHC : ContinuousOn (HC) QSet := hH.continuousOn.mono fun _ h ↦ ⟨hGuard h.1,h.2⟩
  have hR := continuousOn_polygonAffineSmoothRaw hS hξ
    (hL.1.continuousOn.mono inter_subset_left) (hL.2.continuousOn.mono inter_subset_left) hHC hq hqQ hχC param
  obtain ⟨hBij,hInv,hInv',_,hτ,hσ⟩ := harmonicNormalizedSource_transport_realized hn d₀ ha
  have hReadOn := (T.transportedMap_smoothValue_eqOn hTube hσ (hInv.mapsTo hBij.2.2) v ξ hξ hRaw).2
  have hMapsN : EqOn M N ((Src).domain a).surface := by
    intro z hz
    change T.map v (σ z) = A.tube G φ labels (σ z, ξ (σ z))
    exact hReadOn hz
  have hOnto : SurjOn τ openDisc openDisc := by
    intro z hz
    exact ⟨σ z,harmonicSourceTransportInverse_mapsTo_openDisc hn d₀ ha hz,
      hInv' (DiscBoundaryExpansion.openDisc_subset_surface ((Src).domain a) hz)⟩
  have hExact (w : ℂ) (hw : w ∈ openDisc) :
      (R w = (Sₐ).weight w • frame w (cylindricalPolygonResidual (Sₐ) d₀.val Q τ M w)) ∧
      (R w = (Sₐ).weight w • (T.frame v w : Fibre ≃L[ℝ] Fibre)
        (cylindricalPolygonResidual (Sₐ) d₀.val Q τ N w : Fibre)) := by
    have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
    have hv : ξ w ∈ ball (0 : Fibre) T.radius := ball_subset_ball hrT (hAt w hwS).2
    have hx : T.valueAt v w = ξ w := (T.valueAt_eq hwS v).trans
      (T.read_realizes ξ v hξ hRaw ⟨w,hwS⟩)
    obtain ⟨e,he,_⟩ := T.exists_trueFrame_of_tube_eq hTube v w hx hv
    have hp := graphPolygonAffineWeightedResidual_eq_native G φ labels hn d₀ δ A P J hJ degree X κ hκ
      hu hr hGuard hV₀ hK hOff hAmbient ha ha₀ hξ hw (hAt w hwS) e he χ hχ (hKeep w hw) param
    have hτw : τ w ∈ openDisc := harmonicSourceTransport_mapsTo_openDisc hn d₀ a hw
    have hg : M =ᶠ[𝓝 (τ w)] N := hMapsN.eventuallyEq_of_mem
      (mem_of_superset (isOpen_ball.mem_nhds hτw)
        (DiscBoundaryExpansion.openDisc_subset_surface ((Src).domain a)))
    let m : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q τ M w
    let n₀ : Fibre := cylindricalPolygonResidual (Sₐ) d₀.val Q τ N w
    have hmn : m = n₀ :=
      cylindricalPolygonResidual_eq_of_eventuallyEq (I := Iₛ) (d := d₀.val) (Sₐ) Q τ hg
    let f : Fibre ≃L[ℝ] Fibre := frame w
    let e₀ : Fibre ≃L[ℝ] Fibre := e
    have he₀ : e₀.toContinuousLinearMap =
        (mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) (ξ w) : Fibre →L[ℝ] Fibre) := he
    have hE : f n₀ = e₀.symm n₀ :=
      T.transportedFrame_apply_of_tube_eq hTube v τ σ w hx hv e₀ he₀ n₀
    have hf : f m = e₀.symm n₀ := (congrArg (fun k : Fibre ↦ f k) hmn).trans hE
    have hOld : (T.frame v w : Fibre ≃L[ℝ] Fibre) n₀ = e₀.symm n₀ :=
      (T.transportedFrame_apply v τ σ w n₀).symm.trans hE
    exact ⟨hp.trans (congrArg ((Sₐ).weight w • ·) hf.symm),
      hp.trans (congrArg ((Sₐ).weight w • ·) hOld.symm)⟩
  have hAE : ∀ᵐ w ∂(Sₐ).measure, w ∈ openDisc := by
    rw [SobolevData.measure]
    exact ae_restrict_mem isOpen_ball.measurableSet
  have hRzero : R =ᵐ[(Sₐ).measure] 0 := by
    filter_upwards [hZero,hAE] with w hz hw
    exact (hExact w hw).2.trans hz
  exact perturbedCR_of_weightedResidual_ae_zero hS Q M hτ hσ hBij.1 hInv hOnto frame R
    (hR.mono (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)) (fun _ hw ↦ (hExact _ hw).1) hRzero

end JainFirst.NativeInterface.V2
