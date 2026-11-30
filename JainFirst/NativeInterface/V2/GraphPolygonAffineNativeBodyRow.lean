module

public import JainFirst.NativeInterface.V2.GraphPolygonAffineCenteredCoefficients
public import JainFirst.NativeInterface.V2.GraphPolygonCompatibleField
public import JainFirst.NativeInterface.V2.GraphPolygonSeedCoefficient
public import JainFirst.NativeInterface.PolygonBodyPrincipal

/-! The fixed-domain derivative of the selected affine graph section, in
the original cylindrical Sobolev coordinates. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice PolygonBodyLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 4200000

theorem harmonicNormalizedSource_center_inverse_id {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) :
    EqOn ((harmonicNormalizedSource hn d₀).discTransportInverse (harmonicNormalizedSourceCenter hn d₀))
      id d₀.val.surface := by
  intro z hz
  have hτ := harmonicNormalizedSource_center_id hn d₀ hz
  have hi := (harmonicNormalizedSource_transport_realized hn d₀
    (harmonicNormalizedSource_center_mem hn d₀)).2.1 hz
  rw [show (harmonicNormalizedSource hn d₀).discTransport (harmonicNormalizedSourceCenter hn d₀) z =
    z from hτ] at hi
  exact hi

variable {V E O Λ : Type} [Fintype E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Λ →L[ℝ] (ℂ →L[ℝ] ℝ))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Tube" => A.tube G φ labels
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "Jfr" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Frz" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "HC" => graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ P J hJ X κ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j:max => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "τ" => MovingAffineEnds.discTransport (Src) (Center)
local notation "σ" => MovingAffineEnds.discTransportInverse (Src) (Center)
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

include degree in
/-- The actual affine section with the chosen seed has the native graph body
row on its fixed-domain slice. Its coefficients are smooth on the closed
punctured surface and its principal field is compatible there. -/
theorem exists_graphPolygonAffine_center_nativeBodyRow
    (hTube : T.tube = (Tube)) (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω)) (window : Lp ℝ p (μ))
    (hCenter : (0,Center) ∈
      polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r))
    (h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) (FiniteSet U r))
    (h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) (FiniteSet U r))
    (hH : ContDiffOn ℝ ∞ ((HC) ∘ (reassoc)) (FiniteSet U r))
    (param : Λ) (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hWindow : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val) :
    let base := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteSet U r) h₀.continuousOn h₁.continuousOn
    let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH.continuousOn base
    let A₀ := fderiv ℝ (fun b ↦ sectionMap (param,b)) ((0,Center) : (W) × B)
    let fixed := A₀.comp (ContinuousLinearMap.inl ℝ (W) B)
    EqOn (τ) id d₀.val.surface ∧ EqOn (σ) id d₀.val.surface ∧
    HasFDerivAt (fun v : (W) ↦ sectionMap (param,(v,Center))) fixed (0 : W) ∧
    ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
      ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
      (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u).Compatible (C w)) ∧
      EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
      EqOn Jc (fun w ↦ (Jfr) (graphPolygonResidualInput hn d₀ δ A (Center) w 0)) d₀.val.surface ∧
      EqOn Bc (fun w ↦
        fiberHadamardFactor (Frz) (graphPolygonResidualInput hn d₀ δ A (Center) w 0) +
          χ w • polygonAffineFibreCoefficient ((HC) ∘ (reassoc)) param
            ((Center),((((R).clippedSource 0 w),polygonFeatureFirstJet d₀.val (Sₐ) A.features w),0)))
        d₀.val.surface ∧
      (∀ w ∈ d₀.val.surface, Jc w * Jc w = -1) ∧
      ∀ v : W, (fixed v : ℂ → Fibre) =ᵐ[(Sₐ).measure] fun w ↦
        nativeBodyJetRow (polygonPartnerCoordinates (Sₐ) d₀.val d₀.val (τ) (σ) w) (Jc w) (Bc w) (v.val w) := by
  dsimp only
  have hτ : EqOn (τ) id d₀.val.surface := harmonicNormalizedSource_center_id hn d₀
  have hσ : EqOn (σ) id d₀.val.surface := harmonicNormalizedSource_center_inverse_id hn d₀
  have hFinite : IsOpen (FiniteSet U r) := (hU.prod isOpen_ball).preimage
    (contDiff_graphPolygonSectionReassociate (E := E) (n := n)).continuous
  let region := polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r)
  let base := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
    ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteSet U r) h₀.continuousOn h₁.continuousOn
  let sectionMap := polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hH.continuousOn base
  have hRegion : IsOpen region :=
    isOpen_polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) hFinite
  have hSmooth : ContDiffOn ℝ ∞ sectionMap ((univ : Set Λ) ×ˢ region) :=
    contDiffOn_polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window hFinite hH base
      (contDiffOn_polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window hFinite h₀ h₁)
  let state (b : (W) × B) := sectionMap (param,b)
  have hState : ContDiffOn ℝ ∞ state region :=
    hSmooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hb ↦ ⟨mem_univ _,hb⟩)
  have hAt : DifferentiableAt ℝ state ((0,Center) : (W) × B) :=
    ((hState _ hCenter).contDiffAt (hRegion.mem_nhds hCenter)).differentiableAt (by simp)
  have hIn : HasFDerivAt (fun v : (W) ↦ (v,Center)) (ContinuousLinearMap.inl ℝ (W) B) (0 : W) :=
    (hasFDerivAt_id (0 : W)).prodMk (hasFDerivAt_const (Center) (0 : W))
  have hFixed := hAt.hasFDerivAt.comp (0 : W) hIn
  obtain ⟨Jc,Bc,hJc,hBc,hJExact,hBExact,hSq,hRaw⟩ :=
    exists_graphPolygonAffine_center_closedCoefficients G φ labels hn d₀ δ A P J hJ degree X T
      hTube j hJet hU hr hGuard window hCenter h₀ h₁ hH param χ hχ hWindow
  obtain ⟨C,hC,hCJ,_⟩ := exists_graphPolygonCompatibleField G φ labels hn d₀ δ A P J hJ degree X
    T hTube (harmonicNormalizedSource_center_mem hn d₀) Jc hJc hJExact
  refine ⟨hτ,hσ,hFixed,C,Jc,Bc,hJc,hBc,hC,hCJ,hJExact,hBExact,hSq,?_⟩
  intro v
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,nativeBodyJetRow_apply] using hRaw v

end JainFirst.NativeInterface.V2
