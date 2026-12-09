module

public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonAffineCenteredRawJet
public import JainFirst.NativeInterface.PolygonClassicalJet
public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.NativeInterface.PolygonSurfaceLp
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual

/-! The centred map derivative has smooth principal and zeroth coefficients
on the whole original punctured surface, including its actual brane sides. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3500000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Tube" => A.tube G φ labels
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "Jfr" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Frz" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "WC" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

include degree in
theorem exists_graphPolygonAffine_center_closedCoefficients
    (hTube : T.tube = (Tube)) (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω)) (window : Lp ℝ p (μ))
    (hCenter : (0, Center) ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r))
    (h₀ : ContDiffOn ℝ ∞ ((LC) ∘ (reassoc)) (FiniteSet U r))
    (h₁ : ContDiffOn ℝ ∞ ((WC) ∘ (reassoc)) (FiniteSet U r))
    {H : B × Feature → Y →L[ℝ] (ℝ →L[ℝ] Fibre)} (hH : ContDiffOn ℝ ∞ H (FiniteSet U r))
    (param : Y) (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hWin : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val) :
    let F₀ := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
      ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteSet U r) h₀.continuousOn h₁.continuousOn
    let A₀ := fderiv ℝ (fun b ↦ polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window
      hH.continuousOn F₀ (param,b)) ((0,Center) : (W) × B)
    ∃ Jc Bc : ℂ → Fibre →L[ℝ] Fibre,
      ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
      EqOn Jc (fun w ↦ (Jfr) (graphPolygonResidualInput hn d₀ δ A (Center) w 0)) d₀.val.surface ∧
      EqOn Bc (fun w ↦
        fiberHadamardFactor (Frz) (graphPolygonResidualInput hn d₀ δ A (Center) w 0) +
          χ w • polygonAffineFibreCoefficient H param
            ((Center),((((R).clippedSource 0 w),polygonFeatureFirstJet d₀.val (Sₐ) A.features w),0)))
        d₀.val.surface ∧
      (∀ w ∈ d₀.val.surface, Jc w * Jc w = -1) ∧
      let τ := (Mₐ).discTransport (Center)
      let σ := (Mₐ).discTransportInverse (Center)
      ∀ v : W, A₀ (v,0) =ᵐ[(Sₐ).measure] fun w ↦
        polygonTubePrincipal (polygonPartnerCoordinates (Sₐ) d₀.val d₀.val τ σ w) (Jc w) (v.val w) +
          Bc w (v.val w).1 := by
  dsimp only
  let a := (Center)
  let τ := (Mₐ).discTransport a
  let σ := (Mₐ).discTransportInverse a
  let Q (w : ℂ) := graphPolygonResidualInput hn d₀ δ A a w 0
  let Jc := (Jfr) ∘ Q
  let B₀ := (fiberHadamardFactor (Frz)) ∘ Q
  let q₁ (w : ℂ) : B × Feature :=
    (a,((((R).clippedSource 0 w), polygonFeatureFirstJet d₀.val (Sₐ) A.features w),0))
  let C₁ := polygonAffineFibreCoefficient H param ∘ q₁
  let Bc (w : ℂ) := B₀ w + χ w • C₁ w
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  have hParam : a ∈ (Mₐ).transportParameters := harmonicNormalizedSource_center_mem hn d₀
  have hDom : (Mₐ).domain a = d₀.val := harmonicNormalizedSource_center hn d₀
  have hOpen : IsOpen (FiniteSet U r) := (hU.prod isOpen_ball).preimage
    (contDiff_graphPolygonSectionReassociate (E := E) (n := n)).continuous
  have hFeature (w : d₀.val.surface) : (reassoc) (a,(bg j) w) = Q w.val := by
    rw [graphPolygonSectionBackground_apply, harmonicBlockSourceFeature_apply, hJet w]
    rfl
  have hNear (w : d₀.val.surface) : (a,(bg j) w) ∈ FiniteSet U r := by
    have hm := hCenter (subset_closure (mem_range_self w))
    simpa only [relativeJetFeatures_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero] using hm
  have hQMap : MapsTo Q d₀.val.surface (U ×ˢ ball (0 : Fibre) r) := by
    intro w hw
    rw [← hFeature ⟨w,hw⟩]
    exact hNear ⟨w,hw⟩
  have hQ : ContDiffOn ℝ ∞ Q d₀.val.surface :=
    (contDiffOn_graphPolygonResidualInput hn d₀ δ A a).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun w hw ↦ ⟨hw, mem_univ w⟩)
  have hJc : ContDiffOn ℝ ∞ Jc d₀.val.surface :=
    (contDiffOn_graphPolygonResidualComplex G φ labels (u 0) hn d₀ δ P X J hJ).comp hQ (fun _ hw ↦ hGuard (hQMap hw))
  have hFrz := (contDiffOn_graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ).mono hGuard
  have hB₀ : ContDiffOn ℝ ∞ B₀ d₀.val.surface :=
    (contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr) hFrz).comp hQ hQMap
  have hSquare (w : ℂ) (hw : w ∈ d₀.val.surface) : Jc w * Jc w = -1 := by
    obtain ⟨e,he⟩ := T.exists_vertical_of_tube_eq hTube w 0 (mem_ball_self T.radius_pos)
    exact graphPolygonResidualComplex_input_sq G φ labels hn d₀ δ A P J hJ degree X hParam hw 0 e he
  have hRead (w : d₀.val.surface) : q₁ w.val = (a,(bg j) w) := by
    rw [graphPolygonSectionBackground_apply, harmonicBlockSourceFeature_apply, hJet w]
  have hq₁ : ContDiffOn ℝ ∞ q₁ d₀.val.surface := by
    have hc : ContDiffOn ℝ ∞ ((R).clippedSource 0) d₀.val.surface :=
      fun w hw ↦ ((R).clippedSource_contDiffAt 0 hw).contDiffWithinAt
    have hq := contDiffOn_polygonFeatureFirstJet d₀.val (Sₐ) hS A.contDiffOn_features
    exact contDiffOn_const.prodMk ((hc.prodMk hq).prodMk contDiffOn_const)
  have hq₁U : MapsTo q₁ d₀.val.surface (FiniteSet U r) := by
    intro w hw
    rw [hRead ⟨w,hw⟩]
    exact hNear ⟨w,hw⟩
  have hC₁ : ContDiffOn ℝ ∞ C₁ d₀.val.surface :=
    (contDiffOn_polygonAffineFibreCoefficient hOpen hH param).comp hq₁ hq₁U
  refine ⟨Jc,Bc,hJc,hB₀.add (hχ.contDiffOn.smul hC₁),fun _ _ ↦ rfl,fun _ _ ↦ rfl,hSquare,?_⟩
  intro v
  have hWindow (v : W) (w : d₀.val.surface) :
      fderiv ℝ ((WC) ∘ (reassoc)) (a,(bg j) w) (0,(readV) v w) = 0 := by
    have hDiff := ((h₁ _ (hNear w)).contDiffAt (hOpen.mem_nhds (hNear w))).differentiableAt (by simp)
    rw [graphPolygonSectionBackground_apply] at hDiff
    rw [graphPolygonSectionBackground_apply,graphPolygonSectionRead_apply]
    apply fderiv_polygonWindowCoefficient_vertical_zero a (harmonicBlockSourceFeature hn d₀ w,j w)
      0 (T.read v w) ?_ hDiff
    intro z
    rfl
  have hReadV (w : d₀.val.surface) : (readV) v w = (0,T.valueAt v w.val) := by
    rw [graphPolygonSectionRead_apply,T.valueAt_eq w.property]
  have h := fderiv_polygonAffineParameterSection_center_map_ae (Sₐ) d₀.val p F (bg j) (readV) window
    hOpen h₀ h₁ hH a param hCenter hWindow χ hWin v (T.valueAt v) hReadV
  have hValue : ∀ᵐ w : ℂ ∂(Sₐ).measure, (Sₐ).weight w • T.valueAt v w = (v.val w).1 := by
    filter_upwards [(polygonMeasure_absolutelyContinuous_disc (Sₐ)).ae_eq (T.valueAt_ae_openDisc hS v),
      ae_mem_polygonOpenDisc (Sₐ)] with w hw ho
    rw [hw]
    exact congrArg Prod.fst
      (weightedSlots_polygonEuclideanJetCoefficient hS
        (DiscBoundaryExpansion.openDisc_subset_surface d₀.val ho) (v.val w))
  have hValue' : ∀ᵐ w : d₀.val.surface ∂(μ), (Sₐ).weight w.val • T.valueAt v w.val = (v.val w.val).1 := by
    have hRestrict : ∀ᵐ w : ℂ ∂((Sₐ).measure.restrict d₀.val.surface),
        (Sₐ).weight w • T.valueAt v w = (v.val w).1 := by
      rwa [measure_restrict_polygonSurface]
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 hRestrict
  have hRaw (w : d₀.val.surface) :
      (LC) ((reassoc) (a,(bg j) w)) =
       polygonTubePrincipal (polygonPartnerCoordinates (Sₐ) d₀.val d₀.val τ σ w.val) (Jc w.val) +
         (B₀ w.val).comp (ContinuousLinearMap.fst ℝ Fibre (Fibre × Fibre)) := by
    rw [hFeature w, graphPolygonResidualLinearCoefficient,
      graphPolygonResidualPrincipal_input_eq G φ labels hn d₀ δ A P J hJ X hParam w.property,hDom]
    rfl
  let F₀ := polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window
    ((LC) ∘ (reassoc)) ((WC) ∘ (reassoc)) (FiniteSet U r) h₀.continuousOn h₁.continuousOn
  let L : PolygonLp (V := Fibre) (Sₐ) p := fderiv ℝ
    (fun b ↦ polygonAffineParameterSection (Sₐ) d₀.val p F (bg j) (readV) window
      hH.continuousOn F₀ (param,b)) ((0,a) : (W) × B) (v,0)
  let rhs (w : ℂ) := polygonTubePrincipal (polygonPartnerCoordinates (Sₐ) d₀.val d₀.val τ σ w)
    (Jc w) (v.val w) + Bc w (v.val w).1
  have hEnd : polygonSurfaceLpEquiv (Sₐ) d₀.val p L =ᵐ[(μ)] fun w ↦ rhs w.val := by
    filter_upwards [h,hValue'] with w hw hval
    change (polygonSurfaceLpEquiv (Sₐ) d₀.val p L) w = _ at hw
    simp only [Function.comp_apply] at hw
    rw [hw, hRaw w, ← hRead w]
    change polygonTubePrincipal _ (Jc w.val) (v.val w.val) + B₀ w.val (v.val w.val).1 +
      (Sₐ).weight w.val • (χ w.val • C₁ w.val (T.valueAt v w.val)) = rhs w.val
    have hK : (Sₐ).weight w.val • (χ w.val • C₁ w.val (T.valueAt v w.val)) =
        (χ w.val • C₁ w.val) (v.val w.val).1 := by
      rw [← hval, smul_apply, map_smul, smul_smul, smul_smul, mul_comm]
    rw [hK,add_assoc]
    rfl
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    polygonSurfaceLpEquiv_symm_ae (Sₐ) d₀.val p _ hEnd

end JainFirst.NativeInterface.V2
