module

public import JainFirst.NativeInterface.V2.GraphPolygonCompletedResidual
public import JainFirst.NativeInterface.V2.BlockPolygonCollarWindow

/-! The actual completed base section at references satisfying the base equation on their collars. -/

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction Classical ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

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
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n+1) → O)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (F : Fin (n+1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))

local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "Lpₐ" => PolygonLp (V := Fibre) (Sₐ) p
local notation "μ" => polygonSurfaceMeasure (Sₐ) d₀.val
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Tube" => A.tube G φ labels
local notation "Coeff" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Window" => graphPolygonResidualWindowCoefficient G φ labels (u 0) hn d₀ δ P X J hJ

theorem exists_graphPolygonCompletedResidualSection_of_collarSolution
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (hCollar : HarmonicBlockCollarSolution P J hJ degree X d₀ u)
    (background : d₀.val.surface →ᵇ TJet)
    (hBackground : ∀ z : d₀.val.surface, background z = polygonFeatureFirstJet d₀.val (Sₐ) A.features z.val)
    (read : (W) →L[ℝ] (d₀.val.surface →ᵇ Fibre))
    (hRead : ∀ (v : W) (ξ : ℂ → Fibre), ContDiffOn ℝ ∞ ξ d₀.val.surface →
      (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₐ).measure] weightedJet (Sₐ) d₀.val ξ →
        ∀ z : d₀.val.surface, read v z = ξ z.val) :
    ∃ (r : ℝ) (e : ∀ w v, v ∈ ball (0 : Fibre) r → Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)))
      (U : Set (W × B)) (sectionMap : W × B → Lpₐ),
      0 < r ∧ (∀ w v (hv : v ∈ ball (0 : Fibre) r), (e w v hv).toContinuousLinearMap =
        mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v) ∧
      IsOpen U ∧ (0,harmonicNormalizedSourceCenter hn d₀) ∈ U ∧ ContDiffOn ℝ ∞ sectionMap U ∧
      (PerturbedCR (I := Iₛ) (form := form) (d := d₀.val) ((Geom).polygonData n X d₀.val) u →
        sectionMap (0,harmonicNormalizedSourceCenter hn d₀) = 0) ∧
      (∀ b ∈ U, b.2 ∈ (Mₐ).transportParameters) ∧
      (∃ (base : Set Base) (window : Lp ℝ p (μ)),
        let bg := graphPolygonSectionBackground (E := E) hn d₀ background
        let read' := graphPolygonSectionRead hn d₀ δ p F read
        let reassoc := graphPolygonSectionReassociate (E := E) (n := n)
        let joint := reassoc ⁻¹' (base ×ˢ ball (0 : Fibre) r)
        let cf := (Coeff) ∘ reassoc
        let cw := (Window) ∘ reassoc
        ∃ (hf : ContDiffOn ℝ ∞ cf joint) (hw : ContDiffOn ℝ ∞ cw joint),
          IsOpen base ∧
          U = polygonSpatialRegion (Sₐ) d₀.val p F bg read' joint ∧
          sectionMap = polygonSpatialSection (Sₐ) d₀.val p F bg read' window cf cw joint hf.continuousOn hw.continuousOn) ∧
      ∀ b ∈ U, ∀ ξ : ℂ → Fibre, ContDiffOn ℝ ∞ ξ d₀.val.surface →
        (b.1.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₐ).measure] weightedJet (Sₐ) d₀.val ξ →
        (∀ w ∈ d₀.val.surface, ξ w ∈ ball (0 : Fibre) r) ∧
        (sectionMap b : ℂ → Fibre) =ᵐ[(Sₐ).measure] fun w ↦
          if hw : ξ w ∈ ball (0 : Fibre) r then
            (Sₐ).weight w • (e w (ξ w) hw).symm (cylindricalPolygonResidual (Sₐ) d₀.val
              ((Geom).polygonData n X ((Mₐ).domain b.2)) ((Mₐ).discTransport b.2)
              (graphPolygonTransportedTubeMap G φ labels hn d₀ A b.2 ξ) w : Fibre)
          else 0 := by
  obtain ⟨χ,_,_,_,window,hWindow,hχ⟩ :=
    exists_harmonicBlockReferenceResidual_window_of_collarSolution P J hJ degree X hn d₀ δ u hu hCollar p
  obtain ⟨r,e,U,C,hr,he,hU,hCentre,hCont,hZeroSection,hParam,hConstruction,hPhysical⟩ :=
    exists_graphPolygonCompletedResidualSection_of_window G φ labels hn d₀ δ A P J hJ degree X p F
      hu χ window hWindow hχ background hBackground read hRead
  obtain ⟨base,hf,hw,hBase,hRegion,hSection⟩ := hConstruction
  exact ⟨r,e,U,C,hr,he,hU,hCentre,hCont,hZeroSection,hParam,
    ⟨base,window,hf,hw,hBase,hRegion,hSection⟩,hPhysical⟩

end JainFirst.NativeInterface.V2
