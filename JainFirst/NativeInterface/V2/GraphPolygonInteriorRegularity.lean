module

public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonSpatialWeakEquationDisc
public import JainFirst.NativeInterface.PolygonTransportedInteriorRegularity
public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-! Interior smoothness of every zero of the actual completed graph polygon
section on the chosen moving source and the same native rotation tube. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E O : Type} [Fintype E] {n : ℕ}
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
local notation "Base" => ((B × ℂ) × TJet)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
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
local notation "FiniteSet" U:max r:max => Set.preimage (reassoc) (Set.prod U (ball (0 : Fibre) r))

include degree in
/-- The weighted completed zero gives smooth physical and reference displacements
and the same genuine physical map on the moving polygon interior. -/
theorem graphPolygon_spatialSection_zero_smooth_interior
    (hTube : T.tube = (Tube)) (hp : 2 < p)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hGuard : U ×ˢ ball (0 : Fibre) r ⊆ (Ω))
    (window : Lp ℝ p (μ)) (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hWindow : (window : d₀.val.surface → ℝ) =ᵐ[(μ)] fun w ↦ (Sₐ).weight w.val * χ w.val)
    (b : (W) × B) (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) (FiniteSet U r))
    (hParam : b.2 ∈ (Mₐ).transportParameters)
    (h₀ : ContinuousOn ((LC) ∘ (reassoc)) (FiniteSet U r))
    (h₁ : ContinuousOn ((WC) ∘ (reassoc)) (FiniteSet U r))
    (hZero : polygonSpatialSection (Sₐ) d₀.val p F (bg j) (readV) window _ _ _ h₀ h₁ b = 0) :
    ContDiffOn ℝ ∞ (T.valueAt b.1 ∘ (Mₐ).discTransportInverse b.2) openDisc ∧
      ContDiffOn ℝ ∞ (T.valueAt b.1) openDisc ∧
      ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (T.map b.1 ∘ (Mₐ).discTransportInverse b.2) openDisc := by
  let τ := (Mₐ).discTransport b.2
  let σ := (Mₐ).discTransportInverse b.2
  let e := (Mₐ).domain b.2
  let a := T.valueAt b.1
  let q (w : ℂ) (x : Fibre) := graphPolygonResidualInput hn d₀ δ A b.2 w x
  let J₁ (z : ℂ) (x : Fibre) := (Jfr) (q (σ z) x)
  let R₁ (z : ℂ) (x : Fibre) := fiberHadamardFactor (Frz) (q (σ z) x) x +
    (WC) (q (σ z) x) (χ (σ z))
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  obtain ⟨hBij, hInv, hInvInv, _, hτ, hσ⟩ := harmonicNormalizedSource_transport_realized hn d₀ hParam
  have hMapsInv : MapsTo σ e.surface d₀.val.surface := (Mₐ).discTransportInverse_mapsTo hParam
  have hInside (w : ℂ) (hw : w ∈ d₀.val.surface) : q w (a w) ∈ U ×ˢ ball 0 r := by
    let z : d₀.val.surface := ⟨w, hw⟩
    have h := hb (subset_closure (mem_range_self z))
    change (reassoc) (relativeJetFeatures (bg j) (readV) b z) ∈ U ×ˢ ball 0 r at h
    rw [relativeJetFeatures_apply, graphPolygonSectionBackground_apply, graphPolygonSectionRead_apply,
      Prod.mk_add_mk, add_zero, zero_add] at h
    change (((b.2, harmonicBlockSourceFeature hn d₀ z), j z), T.read b.1 z) ∈ U ×ˢ ball 0 r at h
    rwa [harmonicBlockSourceFeature_apply, hJet z, ← T.valueAt_eq hw] at h
  let f (y : ℂ × Fibre) := q (σ y.1) y.2
  let W₀ : Set (ℂ × Fibre) := openDisc ×ˢ univ
  have hOW : IsOpen W₀ := isOpen_ball.prod isOpen_univ
  have hMapσ : MapsTo (fun y : ℂ × Fibre ↦ (σ y.1,y.2)) W₀ (d₀.val.surface ×ˢ univ) :=
    fun y hy ↦ ⟨hMapsInv (DiscBoundaryExpansion.openDisc_subset_surface e hy.1), mem_univ _⟩
  have hσW : ContDiffOn ℝ ∞ (fun y : ℂ × Fibre ↦ σ y.1) W₀ :=
    hσ.comp contDiffOn_fst (fun y hy ↦ DiscBoundaryExpansion.openDisc_subset_surface e hy.1)
  have hF : ContDiffOn ℝ ∞ f W₀ :=
    (contDiffOn_graphPolygonResidualInput hn d₀ δ A b.2).comp (hσW.prodMk contDiffOn_snd) hMapσ
  let W₁ := W₀ ∩ f ⁻¹' (U ×ˢ ball (0 : Fibre) r)
  have hW₁ : IsOpen W₁ := hF.continuousOn.isOpen_inter_preimage hOW (hU.prod isOpen_ball)
  have hfMaps : MapsTo f W₁ (U ×ˢ ball (0 : Fibre) r) := fun _ hh ↦ hh.2
  have hf : ContDiffOn ℝ ∞ f W₁ := hF.mono inter_subset_left
  have hJ₁ : ContDiffOn ℝ ∞ (uncurry J₁) W₁ :=
    (contDiffOn_graphPolygonResidualComplex G φ labels (u 0) hn d₀ δ P X J hJ).comp hf
      (fun _ hh ↦ hGuard (hfMaps hh))
  have hFrz := (contDiffOn_graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ).mono hGuard
  have hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) r) (mem_ball_self hr) hFrz
  have hWC := (contDiffOn_graphPolygonResidualCoefficients G φ labels (u 0) hn d₀ δ P X J hJ hU hr hGuard).2
  have hR₁ : ContDiffOn ℝ ∞ (uncurry R₁) W₁ :=
    ((hHad.comp hf hfMaps).clm_apply contDiffOn_snd).add
      ((hWC.comp hf hfMaps).clm_apply (hχ.comp_contDiffOn (hσW.mono inter_subset_left)))
  have hClose (z : ℂ) (hz : z ∈ openDisc) : (z, a (σ z)) ∈ W₁ :=
    ⟨⟨hz,mem_univ _⟩, hInside _ (hMapsInv (DiscBoundaryExpansion.openDisc_subset_surface e hz))⟩
  have hSq (z : ℂ) (hz : z ∈ openDisc) : J₁ z (a (σ z)) * J₁ z (a (σ z)) = -1 := by
    let w := σ z
    have hw := hMapsInv (DiscBoundaryExpansion.openDisc_subset_surface e hz)
    have ha : a w ∈ ball (0 : Fibre) T.radius := ball_subset_ball hrT (hInside w hw).2
    obtain ⟨E,hE⟩ := T.exists_vertical_of_tube_eq hTube w (a w) ha
    exact graphPolygonResidualComplex_input_sq G φ labels hn d₀ δ A P J hJ degree X hParam hw (a w) E hE
  have hWeak := (T.polygonSpatialSection_zero_weakEquation_openDisc hS (bg j) (readV) window χ
    hWindow h₀ h₁ b hb hZero).2
  apply T.transportedValue_smooth_interior_of_residual hS hτ hσ hBij.1 hMapsInv hInv hInvInv hp
    b.1 J₁ R₁ hW₁ (fun _ hh ↦ hh.1.1) hJ₁ hR₁ hClose hSq
  filter_upwards [hWeak] with w hw
  obtain ⟨hws, hEq⟩ := hw
  let z : d₀.val.surface := ⟨w,hws⟩
  let D₀ := (polygonEuclideanJetCoefficient (Sₐ) w (b.1.val w)).2
  have hstate : (reassoc) (b.2, (bg j) z + (readV) b.1 z) = q w (a w) := by
    rw [graphPolygonSectionBackground_apply, graphPolygonSectionRead_apply, Prod.mk_add_mk,
      add_zero, zero_add]
    change (((b.2, harmonicBlockSourceFeature hn d₀ z), j z), T.read b.1 z) = _
    rw [harmonicBlockSourceFeature_apply, hJet z, ← T.valueAt_eq hws]
    rfl
  change (LC) ((reassoc) _) (a w,D₀ ((Sₐ).first w),D₀ ((Sₐ).second w)) +
    (WC) ((reassoc) _) (χ w) = 0 at hEq
  rw [hstate, graphPolygonResidualLinearCoefficient, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', graphPolygonResidualPrincipal_input_eq G φ labels hn d₀ δ A P J hJ X hParam hws] at hEq
  change polygonTubePrincipal (polygonPartnerCoordinates (Sₐ) d₀.val e τ σ w) (J₁ (τ w) (a w))
    (a w,D₀ ((Sₐ).first w),D₀ ((Sₐ).second w)) + R₁ (τ w) (a w) = 0
  dsimp only [J₁, R₁]
  have hleft : σ (τ w) = w := hInv hws
  rw [hleft, ← add_assoc]
  exact hEq

end JainFirst.NativeInterface.V2
