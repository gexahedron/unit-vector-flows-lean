module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSeedTube
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSeedNativeMap
public import JainFirst.NativeInterface.V2.GraphPolygonAffineComposition
public import JainFirst.NativeInterface.V2.GraphPolygonAffineMarkedReadback
public import JainFirst.NativeInterface.V2.GraphPolygonAffineZeroEquation
public import JainFirst.NativeInterface.PolygonWeightedCenterZero
public import JainFirst.NativeInterface.PolygonValueTubeTransportResidual
public import JainFirst.NativeInterface.PolygonValueTubeTransportReadback
public import JainFirst.NativeInterface.V2.HarmonicSourceInterior
import all JainFirst.NativeInterface.PolygonCylindricalResidual
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.SliceBlockGeometry

/-! The concrete selected completed section at the actual marked native
polygon, with a genuine native representation for all its regional zeros. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Λ V E : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Λ →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Λ →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))
  (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Polygon
    ((blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))


variable (δ : ℝ)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "J₀" => potentialProductStructure D
local notation "hJ" => Native.Slice.Block.productStructure_compatible D
local notation "L" => V2.decoratedLabels G
local notation "η" => (fun r y w q ↦ κ r w q y)
local notation "hη" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "Base" => blockFloerGeometry pair (J₀) (hJ) degree
local notation "Selected" y:max => blockSeedParameterGeometry (η) (hη) (Base) y
local notation "labels" => FloerGeometry.sideLabels X
local notation "ends" => FloerGeometry.endPaths (Selected a) X x z
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Features" => ((B × ℂ) × TJet)
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "μ" => polygonSurfaceMeasure (S) d₀.val
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "planes" A:max => GraphPolygonReferenceField.planes G φ (labels) A u.onSide
local notation "W" A:max => PolygonW1p (S) d₀.val (planes A) 4
local notation "LC" => graphPolygonResidualLinearCoefficient G φ (labels) (u.toFun 0) hn d₀ δ pair X (J₀) (hJ)
local notation "WC" => graphPolygonResidualWindowCoefficient G φ (labels) (u.toFun 0) hn d₀ δ pair X (J₀) (hJ)
local notation "HC" => graphPolygonSeedParameterCoefficient G φ (labels) (u.toFun 0) hn d₀ δ pair (J₀) (hJ) X κ
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ (labels) (u.toFun 0) hn d₀ δ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j:max => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" A:max T:max => graphPolygonSectionRead hn d₀ δ 4 (planes A) (PolygonValueTube.read T)

include hH hRound x z in
/-- The selected equation on the literal polygon completion has one jointly
smooth section. Its centre and every regional zero are genuine native maps. -/
theorem exists_graphPolygonSeed_localModel
    (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 → (pair a b).complexStructure.freezeSmooth t = (J₀)) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (j : d₀.val.surface →ᵇ TJet)
      (T : PolygonValueTube (I := Iₛ) (M := D → UnitSphere) d₀.val (S) (planes A) 4)
      (base : Set Features) (r : ℝ) (χ : ℂ → ℝ) (window : Lp ℝ 4 (μ)),
      let U := (reassoc) ⁻¹' (base ×ˢ ball (0 : Fibre) r)
      let region := polygonSpatialRegion (S) d₀.val 4 (planes A) (bg j) (readV A T) U
      T.tube = A.tube G φ (labels) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w v (hv : v ∈ ball (0 : Fibre) T.radius) (k : Fibre),
        ‖tangentSpaceCastModel Iₛ (T.tube (w,v)) (T.vertical w v hv k)‖ ≤ C * ‖k‖ ∧
        ‖k‖ ≤ C * ‖tangentSpaceCastModel Iₛ (T.tube (w,v)) (T.vertical w v hv k)‖) ∧
      (∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (S) A.features w.val) ∧
      IsOpen base ∧ 0 < r ∧ r ≤ T.radius ∧ base ×ˢ ball (0 : Fibre) r ⊆ (Ω) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ (range d₀.val.puncture)ᶜ ∧
      (window =ᵐ[(μ)] fun w ↦ (S).weight w.val * χ w.val) ∧
      IsOpen region ∧ (0,Center) ∈ region ∧
      region ⊆ T.region ((Src).transportParameters) ∧
      ∃ (h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) U)
        (h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) U)
        (hH₁ : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) U),
        let s₀ := polygonSpatialSection (S) d₀.val 4 (planes A) (bg j) (readV A T) window
          ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) U h₀.continuousOn h₁.continuousOn
        let sectionMap := polygonAffineParameterSection (S) d₀.val 4 (planes A) (bg j) (readV A T)
          window hH₁.continuousOn s₀
        ContDiffOn ℝ ∞ sectionMap ((univ : Set Λ) ×ˢ region) ∧
        (∀ param : Λ, sectionMap (param,(0,Center)) =ᵐ[(S).measure] fun w ↦ T.weightedFrame 0 u.toFun w
          (((Selected param).polygonData n X d₀.val).residualAlong u.toFun w ((S).first w))) ∧
        sectionMap (a,(0,Center)) = 0 ∧
        (∀ b ∈ region, ∀ (ξ : ℂ → Fibre), ContDiffOn ℝ ∞ ξ d₀.val.surface →
          (b.1.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(S).measure] weightedJet (S) d₀.val ξ →
          ∀ param : Λ,
            let d := (Src).domain b.2
            let τ := (Src).discTransport b.2
            let σ := (Src).discTransportInverse b.2
            let Q := (Selected param).polygonData n X d
            let m := T.map b.1 ∘ σ
            ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ m d.surface ∧
            sectionMap (param,b) =ᵐ[(S).measure] fun w ↦
              (S).weight w • T.transportedFrame b.1 τ σ w
                (Q.residualAlong m (τ w) (fderivWithin ℝ τ d₀.val.surface w ((S).first w)))) ∧
        ∀ b ∈ region, ∀ param : Λ, sectionMap (param,b) = 0 →
          ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
          ∃ w : Polygon ((Selected param).polygonData n X ((Src).domain b.2)) ((L) ∘ (labels)) (ends),
            w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2 := by
  obtain ⟨A,j,T,hTube,hJet,hCollar,hNorm⟩ :=
    exists_graphPolygonSeed_tube_and_background G φ pair hH hRound degree (η) (hη) a hn X d₀ x z u δ hδ.le
  obtain ⟨ε,K,χ,window,r,U,hε,hK,hKD,hχ,hχC,hχCompact,hχSupp,hWindow,hKeep,hOff,hAmbient,hV,hr,hrT,
    hU,hGuard,hRegion,hCenter,hParam,h₀,h₁,hH₁,hSmooth⟩ :=
    exists_graphPolygonAffineComposition G φ (labels) hn d₀ δ A pair (J₀) (hJ) degree X κ hκ T
      u.smooth hCollar j hJet
  have hMark := graphPolygonAffineSection_marked_readback G φ (labels) hn d₀ δ A pair (J₀) (hJ) degree X κ hκ T
    hTube u.smooth j hJet hr hrT hGuard isOpen_ball (mem_ball_self hε) hKD hOff hAmbient window χ hχ hWindow
    hCenter (hKeep (Center) (harmonicNormalizedSource_center_mem hn d₀))
      h₀.continuousOn h₁.continuousOn hH₁.continuousOn
  refine ⟨A,j,T,U,r,χ,window,hTube,hNorm,hJet,hU,hr,hrT,hGuard,hχC,hχCompact,hχSupp,hWindow,hRegion,hCenter,
    ?_,h₀,h₁,hH₁,hSmooth,hMark,?_,?_,?_⟩
  · intro b hb
    exact ⟨(norm_read_lt_of_mem_graphPolygonSpatialRegion hn d₀ δ T j hb).trans_le hrT, hV (hParam b hb)⟩
  · exact polygonLp_eq_zero_of_weightedResidualAlong_ae ((Selected a).polygonData n X d₀.val) u.toFun
      u.equation ((S).first) (fun w ↦ (T.weightedFrame 0 u.toFun w).toContinuousLinearMap) _ (hMark a)
  · intro b hb ξ hξ hRaw param
    let d := (Src).domain b.2
    let τ := (Src).discTransport b.2
    let σ := (Src).discTransportInverse b.2
    let Q := (Selected param).polygonData n X d
    let N := graphPolygonTransportedTubeMap G φ (labels) hn d₀ A b.2 ξ
    have hp : b.2 ∈ (Src).transportParameters := hV (hParam b hb)
    have hσ := harmonicNormalizedSource_inverse_contDiffOn hn d₀ hp
    have hσMaps : MapsTo σ d.surface d₀.val.surface := (Src).discTransportInverse_mapsTo hp
    obtain ⟨hSmoothMap,hMap⟩ := T.transportedMap_smoothValue_eqOn hTube hσ hσMaps b.1 ξ hξ hRaw
    have hN : EqOn (T.map b.1 ∘ σ) N d.surface := hMap
    refine ⟨hSmoothMap,?_⟩
    have hExact := graphPolygonAffineSection_core_readback G φ (labels) hn d₀ δ A pair (J₀) (hJ)
      degree X κ hκ T hTube u.smooth j hJet hr hrT hGuard isOpen_ball hKD hOff hAmbient window χ hχ hWindow
      b hb hp (hParam b hb) (hKeep b.2 hp) h₀.continuousOn h₁.continuousOn hH₁.continuousOn ξ hξ hRaw param
    exact hExact.trans (T.transportedWeightedNativeResidual_ae Q b.1
      (harmonicSourceTransport_mapsTo_openDisc hn d₀ b.2) hN)
  · intro b hb param hZero
    have hp : b.2 ∈ (Src).transportParameters := hV (hParam b hb)
    obtain ⟨hξ,hEq⟩ := graphPolygonAffineSection_zero_perturbedCR G φ (labels) hn d₀ δ A u.onSide pair (J₀)
      (hJ) degree X κ hκ T hTube u.smooth hBoundary j hJet hU hr hrT hGuard isOpen_ball hKD hOff hAmbient
      window χ hχ hχC hWindow b hb hp (hParam b hb) (hKeep b.2 hp)
      h₀.continuousOn h₁.continuousOn hH₁ param hZero
    exact ⟨hξ,exists_graphPolygonSeed_nativeMap G φ pair hH hRound degree (η) (hη) a hn X d₀ x z u A δ
      hδ j hJet T hTube b.1 hξ hp param hEq⟩

end JainFirst.Floer.V4
