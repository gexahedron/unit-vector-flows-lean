module

public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.V2.GraphPolygonResidualCoefficients
public import JainFirst.NativeInterface.PolygonFeatureFirstJet
import all JainFirst.NativeInterface.PolygonSpatialSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Analysis.RelativeJetSection

/-! The actual smooth spatial composition on the original completed graph polygon model. -/

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "Base" => ((B × ℂ) × TJet)

variable (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ) {u : ℂ → Dart E → UnitSphere}
  (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (X : Fin (n+1) → O)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (F : Fin (n+1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))

local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "Lpₐ" => PolygonLp (V := Fibre) (Sₐ) p
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Tube" => A.tube G φ labels
local notation "Coeff" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Window" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ

/-- Assemble the smooth spatial section from the actual finite coefficients,
the original tube frame, and a weighted compact window on the same source. -/
theorem exists_graphPolygonCompletedSpatialComposition
    (background : d₀.val.surface →ᵇ TJet)
    (hBackground : ∀ z : d₀.val.surface, background z = polygonFeatureFirstJet d₀.val (Sₐ) A.features z.val)
    (read : (W) →L[ℝ] (d₀.val.surface →ᵇ Fibre)) (window : Lp ℝ p (μ)) :
    ∃ (r : ℝ) (base : Set Base)
      (e : ∀ w v, v ∈ ball (0 : Fibre) r → Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v))),
      let bg := graphPolygonSectionBackground (E := E) hn d₀ background
      let read' := graphPolygonSectionRead hn d₀ δ p F read
      let reassoc := graphPolygonSectionReassociate (E := E) (n := n)
      let joint := reassoc ⁻¹' (base ×ˢ ball (0 : Fibre) r)
      let cf := (Coeff) ∘ reassoc
      let cw := (Window) ∘ reassoc
      ∃ (hf : ContDiffOn ℝ ∞ cf joint) (hw : ContDiffOn ℝ ∞ cw joint),
        let U := polygonSpatialRegion (Sₐ) d₀.val p F bg read' joint
        let C := polygonSpatialSection (Sₐ) d₀.val p F bg read' window cf cw joint hf.continuousOn hw.continuousOn
        0 < r ∧ IsOpen base ∧
        base ×ˢ ball (0 : Fibre) r ⊆ graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ ∧
        (∀ w v (hv : v ∈ ball (0 : Fibre) r), (e w v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v) ∧
        IsOpen U ∧ (0,harmonicNormalizedSourceCenter hn d₀) ∈ U ∧
        ContDiffOn ℝ ∞ C U ∧ (∀ b ∈ U, b.2 ∈ (Mₐ).transportParameters) ∧
        ∀ b : W × B, b ∈ U → ∀ z : d₀.val.surface,
          (((b.2,harmonicBlockSourceFeature hn d₀ z),background z),read b.1 z) ∈ base ×ˢ ball 0 r := by
  classical
  obtain ⟨Uₜ,rₜ,hUₜ,hrₜ,hCompact,hGuardₜ⟩ := exists_graphPolygonAmbientCoefficientGuard G φ labels (u 0)
  obtain ⟨r₀,_,hr₀,_,_,e₀,he₀,_⟩ := A.exists_tube_radius G φ labels
  let r := min r₀ rₜ
  have hr : 0 < r := lt_min hr₀ hrₜ
  let e (w : ℂ) (v : Fibre) (hv : v ∈ ball (0 : Fibre) r) :=
    e₀ w v (ball_subset_ball (min_le_left _ _) hv)
  have he (w : ℂ) (v : Fibre) (hv : v ∈ ball (0 : Fibre) r) : (e w v hv).toContinuousLinearMap =
      mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v := he₀ w v _
  let U₀ := graphPolygonSectionBase (E := E) hn d₀ δ Uₜ
  have hU₀ : IsOpen U₀ := isOpen_graphPolygonSectionBase (E := E) hn d₀ δ hUₜ
  have hG : U₀ ×ˢ ball (0 : Fibre) r ⊆ graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ :=
    fun _ hq ↦ ⟨hq.1.1,hGuardₜ ⟨hq.1.2.2,ball_subset_ball (min_le_right _ _) hq.2⟩⟩
  let reassoc := graphPolygonSectionReassociate (E := E) (n := n)
  let U₁ := reassoc ⁻¹' (U₀ ×ˢ ball (0 : Fibre) r)
  have hrAssoc := (contDiff_graphPolygonSectionReassociate (E := E) (n := n))
  have hU₁ : IsOpen U₁ := (hU₀.prod isOpen_ball).preimage hrAssoc.continuous
  let cf := (Coeff) ∘ reassoc
  let cw := (Window) ∘ reassoc
  have hf₀ := contDiffOn_graphPolygonResidualCoefficients G φ labels (u 0) hn d₀ δ P X J hJ hU₀ hr hG
  have hCf : ContDiffOn ℝ ∞ cf U₁ := hf₀.1.comp hrAssoc.contDiffOn (fun _ h ↦ h)
  have hCw : ContDiffOn ℝ ∞ cw U₁ := hf₀.2.comp hrAssoc.contDiffOn (fun _ h ↦ h)
  let bg := graphPolygonSectionBackground (E := E) hn d₀ background
  let read' := graphPolygonSectionRead hn d₀ δ p F read
  let U := polygonSpatialRegion (Sₐ) d₀.val p F bg read' U₁
  let C := polygonSpatialSection (Sₐ) d₀.val p F bg read' window cf cw U₁ hCf.continuousOn hCw.continuousOn
  have hCentre : (0,harmonicNormalizedSourceCenter hn d₀) ∈ U :=
    graphPolygonSectionCenter_mem hn d₀ δ p F hr hCompact background
      (fun z ↦ by rw [hBackground z]; exact A.features_range_subset (mem_range_self z.val)) read
  have hAt (b : W × B) (hb : b ∈ U) (z : d₀.val.surface) :
      (((b.2,harmonicBlockSourceFeature hn d₀ z),background z),read b.1 z) ∈ U₀ ×ˢ ball 0 r := by
    change closure (range (relativeJetFeatures bg read' b)) ⊆ U₁ at hb
    have hm := hb (subset_closure (mem_range_self z))
    change reassoc (relativeJetFeatures bg read' b z) ∈ U₀ ×ˢ ball 0 r at hm
    simpa only [relativeJetFeatures_apply, bg, read', graphPolygonSectionBackground_apply,
      graphPolygonSectionRead_apply, reassoc, graphPolygonSectionReassociate, Prod.mk_add_mk, add_zero,zero_add] using hm
  have hParam (b : W × B) (hb : b ∈ U) : b.2 ∈ (Mₐ).transportParameters := by
    have hz₀ : (0 : ℂ) ∈ d₀.val.surface := DiscBoundaryExpansion.openDisc_subset_surface _ (mem_ball_self zero_lt_one)
    exact (hAt b hb ⟨0,hz₀⟩).1.2.1
  exact ⟨r,U₀,e,hCf,hCw,hr,hU₀,hG,he,isOpen_polygonSpatialRegion _ _ _ _ _ _ hU₁,hCentre,
    contDiffOn_polygonSpatialSection _ _ _ _ _ _ _ hU₁ hCf hCw,hParam,hAt⟩

end JainFirst.NativeInterface.V2
