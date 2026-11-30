module

public import JainFirst.NativeInterface.PolygonWeakInteriorRestriction
public import JainFirst.NativeInterface.V2.GraphPolygonClosedAffineWeakEquation
public import JainFirst.NativeInterface.V2.GraphPolygonClosedAffineRawCoefficients
public import JainFirst.NativeInterface.PolygonSourceWeakRHSDomain
public import JainFirst.NativeInterface.V2.GraphPolygonBoundaryRegularity
public import JainFirst.NativeInterface.V2.GraphPolygonAffineTubeRegion
public import JainFirst.Floer.V4.PolygonCharts.GraphBraneAdaptedChart
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonValueTube
public import JainFirst.Floer.ConsecutiveBlockSmoothDomain
import JainFirst.DiscBoundaryExpansionPartition
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonTransportedInteriorRegularity
public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-! Smoothness on the entire punctured surface for an actual completed
graph polygon zero, including every labelled boundary side. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 4500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  [Fintype V] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  (hSide : ∀ i, MapsTo u (d₀.val.side i) (Floer.V2.decoratedLabels G (labels i)))
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) (A.planes G φ labels hSide) 4)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "Tube" => A.tube G φ labels
local notation "F" => A.planes G φ labels hSide
local notation "W" => PolygonW1p (Sₐ) d₀.val F 4
local notation "Guard" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "Jfr" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Frz" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ 4 F T.read
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

include degree in
/-- Every completed graph polygon zero is smooth through its actual labelled sides. -/
theorem graphPolygon_affineSection_zero_smooth_closed
    (hTube : T.tube = (Tube))
    (hPair : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Guard))
    (window : Lp ℝ 4 (μ)) (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hWindow : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val)
    (b : (W) × B) (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val 4 F (bg j) (readV) (FiniteSet U r))
    (hParam : b.2 ∈ (Mₐ).transportParameters)
    (h₀ : ContinuousOn ((LC) ∘ (reassoc)) (FiniteSet U r))
    (h₁ : ContinuousOn ((WC) ∘ (reassoc)) (FiniteSet U r))
    {K : Base × Fibre → Y →L[ℝ] (ℝ →L[ℝ] Fibre)}
    (hK : ContDiffOn ℝ ∞ K (U ×ˢ ball (0 : Fibre) r)) (param : Y)
    (hZero : polygonAffineParameterSection (Sₐ) d₀.val 4 F (bg j) (readV) window
      ((hK.comp (contDiff_graphPolygonSectionReassociate (E := E) (n := n)).contDiffOn
        (fun q (h : q ∈ FiniteSet U r) ↦ h)).continuousOn)
      (polygonSpatialSection (Sₐ) d₀.val 4 F (bg j) (readV) window _ _ _ h₀ h₁) (param,b) = 0) :
    let e := (Mₐ).domain b.2
    let σ := (Mₐ).discTransportInverse b.2
    ContDiffOn ℝ ∞ (T.valueAt b.1 ∘ σ) e.surface ∧
      ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
      ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (T.map b.1 ∘ σ) e.surface := by
  let e := (Mₐ).domain b.2
  let σ := (Mₐ).discTransportInverse b.2
  let τ := (Mₐ).discTransport b.2
  let a := T.valueAt b.1
  let Q := (blockFloerGeometry (L := L) P J hJ degree).polygonData n X e
  let J₁ (z : ℂ) (x : Fibre) := (Jfr) (graphPolygonResidualInput hn d₀ δ A b.2 (σ z) x)
  have hKr : ContDiffOn ℝ ∞ (K ∘ (reassoc)) (FiniteSet U r) :=
    hK.comp (contDiff_graphPolygonSectionReassociate (E := E) (n := n)).contDiffOn (fun _ h ↦ h)
  have hWeak := graphPolygon_affineSection_zero_physicalWeak
    G φ labels hn d₀ δ A P J hJ degree X T hTube j hJet hrT window χ hWindow b hb hParam h₀ h₁
      hKr.continuousOn param hZero
  let q (w : ℂ) (x : Fibre) := graphPolygonResidualInput hn d₀ δ A b.2 w x
  let R₁ (z : ℂ) (x : Fibre) := fiberHadamardFactor (Frz) (q (σ z) x) x +
    (WC) (q (σ z) x) (χ (σ z)) + K (q (σ z) x) param (χ (σ z))
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  have hMaps : MapsTo σ e.surface d₀.val.surface := (Mₐ).discTransportInverse_mapsTo hParam
  obtain ⟨hBij,hInv,hInv',_,hτ,hσ⟩ := harmonicNormalizedSource_transport_realized hn d₀ hParam
  have hRaw : ∃ V : Set (ℂ × Fibre), IsOpen V ∧
      ContDiffOn ℝ ∞ (uncurry J₁) (V ∩ (e.surface ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ (uncurry R₁) (V ∩ (e.surface ×ˢ univ)) ∧
      (∀ q ∈ V ∩ (e.surface ×ˢ univ), J₁ q.1 q.2 * J₁ q.1 q.2 = -1) ∧
      ∀ z ∈ e.surface, (z,(a ∘ σ) z) ∈ V :=
    exists_graphPolygonClosedAffineRawCoefficients
      G φ labels hn d₀ δ A P J hJ degree X T hTube j hJet hU hr hrT hGuard χ hχ b hb hParam hK param
  obtain ⟨V,hV,hJC,hηC,hGraph⟩ := exists_polygonPhysicalWeakRHS_of_transport
    (τ := τ) (σ := σ) hS hτ hσ hBij.1 hMaps hInv J₁ R₁ (a ∘ σ) hRaw
  let UInterior := V ∩ (openDisc ×ˢ (univ : Set Fibre))
  have hUInterior : IsOpen UInterior := hV.inter (isOpen_ball.prod isOpen_univ)
  have hSInterior := DiscBoundaryExpansion.openDisc_subset_surface e
  have hSub : UInterior ⊆ V ∩ (e.surface ×ˢ (univ : Set Fibre)) :=
    fun _ h ↦ ⟨h.1,hSInterior h.2.1,h.2.2⟩
  have hGraphInterior (z : ℂ) (hz : z ∈ openDisc) : (z,(a ∘ σ) z) ∈ UInterior :=
    ⟨(hGraph z (hSInterior hz)).1,hz,mem_univ _⟩
  have hSq : ∀ᵐ z ∂((volume : Measure ℂ).restrict openDisc), J₁ z ((a ∘ σ) z) * J₁ z ((a ∘ σ) z) = -1 := by
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet openDisc)] with z hz
    exact (hGraph z (hSInterior hz)).2
  have hInterior : ContDiffOn ℝ ∞ (a ∘ σ) openDisc :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (Ω := ⟨openDisc,isOpen_ball⟩) (by norm_num) hUInterior
      (hJC.mono hSub) (hηC.mono hSub) hGraphInterior hSq (isWeakCauchyRiemannOn_polygon_openDisc hWeak)
  have hFrame (z : ℂ) (hz : z ∈ e.surface) :
      let x := a (σ z)
      ∃ R₀ : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (σ z,x)),
        R₀.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (σ z,v)) x ∧
        J₁ z x = R₀.symm.toContinuousLinearMap.comp
          (((Q.complexStructure z).toEndomorphism ((Tube) (σ z,x))).comp R₀.toContinuousLinearMap) := by
    dsimp only
    let w := σ z
    have hw := hMaps hz
    have hVal : a w ∈ ball (0 : Fibre) T.radius :=
      ball_subset_ball hrT (graphPolygonResidualInput_valueAt_mem hn d₀ δ T A j hJet hb hw).2
    obtain ⟨R₀,hR₀⟩ := T.exists_vertical_of_tube_eq hTube w (a w) hVal
    refine ⟨R₀,hR₀,?_⟩
    have hj : J₁ z (a w) = R₀.symm.toContinuousLinearMap.comp
        (((Q.complexStructure (τ w)).toEndomorphism ((Tube) (w,a w))).comp R₀.toContinuousLinearMap) :=
      (graphPolygonResidualInput_frame_eq_native G φ labels hn d₀ δ A P J hJ degree X hParam hw
        (a w) R₀ hR₀).2.2
    have h : τ w = z := hInv' hz
    rwa [h] at hj
  have hSmooth : ContDiffOn ℝ ∞ (a ∘ σ) e.surface := by
    intro z hz
    by_cases hzi : z ∈ openDisc
    · exact ((hInterior z hzi).contDiffAt (isOpen_ball.mem_nhds hzi)).contDiffWithinAt
    · have hzBoundary : z ∈ discBoundary :=
        mem_sphere.2 (le_antisymm (mem_closedBall.1 hz.1) (le_of_not_gt (mt mem_ball.2 hzi)))
      have hzSides : z ∈ ⋃ i, e.side i := by
        rw [DiscBoundaryExpansion.originalSides_partition]
        exact ⟨hz,hzBoundary⟩
      obtain ⟨i,hi⟩ := mem_iUnion.1 hzSides
      let brane := graphBranes G φ (Floer.V2.decoration (labels i))
      have hTrace (w : ℂ) (hw : w ∈ e.side i) : T.map b.1 (σ w) ∈ brane.support := by
        exact A.polygonValueTube_map_mem_side G φ labels hSide hTube b.1
          ((Mₐ).discTransportInverse_mapsTo_side hParam i hw)
      obtain ⟨ψ,hψ,had⟩ := exists_graphBrane_adaptedChart_of_compatible G φ J hJ
        (Floer.V2.decoration (labels i)) (T.map b.1 (σ z)) (hTrace z hi)
      exact graphPolygon_weakValue_smoothAt_side
        G φ labels hn d₀ δ A P J hJ degree X T hTube b.1 hParam hV ψ J had hi hψ hJC hηC hGraph hWeak hTrace
        ((blockFloerGeometry_boundaryStructures (L := L) P J hJ degree hPair).2.2 n X e i) hFrame
  have hReference : ContDiffOn ℝ ∞ a d₀.val.surface :=
    (hSmooth.comp hτ hBij.1).congr (fun w hw ↦ congrArg a (hInv hw).symm)
  refine ⟨hSmooth,hReference,?_⟩
  exact T.tube_smooth.comp (hσ.prodMk hSmooth).contMDiffOn (fun w hw ↦ ⟨hMaps hw,mem_univ _⟩)

end JainFirst.NativeInterface.V2
