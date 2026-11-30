module

public import JainFirst.NativeInterface.V2.GraphPolygonWeightedResidual
public import JainFirst.NativeInterface.V2.BlockPolygonReferenceCenter
public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.V2.GraphPolygonCompletedSpatialComposition
import all JainFirst.NativeInterface.PolygonSpatialSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Analysis.RelativeJetSection

/-! The physical graph-polygon residual on the original completed weighted jets. -/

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

/-- Construct the smooth section from the literal two tube jets and the
completed value reader. On every smooth weighted jet it is the physical
cylindrical residual in the same certified tube frame and original measure. -/
theorem exists_graphPolygonCompletedResidualSection_of_window
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (χ : ℂ → ℝ) (window : Lp ℝ p (μ))
    (hWindow : window =ᵐ[μ] fun z ↦ (Sₐ).weight z.val * χ z.val)
    (hχ : ∀ a ∈ (Mₐ).transportParameters, ∀ w ∈ openDisc,
      χ w • harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w =
        harmonicBlockReferenceResidual P J hJ degree X hn d₀ δ u a w)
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
      (∃ (base : Set Base),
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
  obtain ⟨r,U₀,e,hCf,hCw,hr,hU₀,hG,he,hU,hCentre,hCont,hParam,hAt⟩ :=
    exists_graphPolygonCompletedSpatialComposition G φ labels hn d₀ δ A P J hJ X p F
      background hBackground read window
  let reassoc := graphPolygonSectionReassociate (E := E) (n := n)
  let U₁ := reassoc ⁻¹' (U₀ ×ˢ ball (0 : Fibre) r)
  let cf := (Coeff) ∘ reassoc
  let cw := (Window) ∘ reassoc
  let bg := graphPolygonSectionBackground (E := E) hn d₀ background
  let read' := graphPolygonSectionRead hn d₀ δ p F read
  let U := polygonSpatialRegion (Sₐ) d₀.val p F bg read' U₁
  let C := polygonSpatialSection (Sₐ) d₀.val p F bg read' window cf cw U₁ hCf.continuousOn hCw.continuousOn
  have hOpen : ∀ᵐ z : d₀.val.surface ∂(μ), z.val ∈ openDisc := by
    have h : ∀ᵐ y ∂(Sₐ).measure.restrict d₀.val.surface, y ∈ openDisc := by
      rw [measure_restrict_polygonSurface,SobolevData.measure]
      exact ae_restrict_mem isOpen_ball.measurableSet
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 h
  let c := harmonicNormalizedSourceCenter hn d₀
  have hc : c ∈ (Mₐ).transportParameters := harmonicNormalizedSource_center_mem hn d₀
  have hZeroSection (hZero : PerturbedCR (I := Iₛ) (form := form) (d := d₀.val)
      ((Geom).polygonData n X d₀.val) u) : C (0,c) = 0 := by
    apply (polygonSurfaceLpEquiv (V := Fibre) (Sₐ) d₀.val p).injective
    rw [map_zero]
    apply Lp.ext
    have hOn := polygonSpatialSection_surface_ae (Sₐ) d₀.val p F bg read' window cf cw U₁
      hCf.continuousOn hCw.continuousOn (0,c) hCentre
    have hRaw : (fun z : d₀.val.surface ↦ (0 : W).val z.val) =ᵐ[μ] 0 := by
      have h : ((0 : W).val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₐ).measure.restrict d₀.val.surface] 0 := by
        rw [measure_restrict_polygonSurface]
        exact Lp.coeFn_zero (Fibre × Fibre × Fibre) p (Sₐ).measure
      exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 h
    filter_upwards [hOn,hOpen,hRaw,Lp.coeFn_zero Fibre p (μ)] with z hz hzo hz₀ hzZ
    rw [hz,hz₀,hzZ]
    change cf (c,bg z + read' (0 : W) z) 0 +
      cw (c,bg z + read' (0 : W) z) (window z) = 0
    rw [map_zero,zero_add]
    let q := graphPolygonResidualInput hn d₀ δ A c z.val 0
    have hQ : reassoc (c,bg z + read' (0 : W) z) = q := by
      rw [graphPolygonSectionBackground_apply,graphPolygonSectionRead_apply]
      simp only [map_zero,FunLike.coe_zero,Pi.zero_apply,Prod.mk_zero_zero,add_zero,hBackground z,
        harmonicBlockSourceFeature_apply,reassoc,graphPolygonSectionReassociate,q,graphPolygonResidualInput]
    obtain ⟨L₀,hFro⟩ := graphPolygonResidualFrozen_zero_linear G φ labels hn d₀ δ A P J hJ degree X
      hu hc hzo
    rw [harmonicBlockReferenceResidual_center_zero hn d₀ δ P J hJ degree X hZero hzo,map_zero] at hFro
    have hQ₀ : (q.1,(0 : Fibre)) = q := rfl
    have hFq : graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ q = 0 := hFro
    change (Window) (reassoc (c,bg z + read' (0 : W) z)) (window z) = 0
    rw [hQ]
    simp only [graphPolygonResidualWindowCoefficient,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,hQ₀,hFq,smul_zero]
  refine ⟨r,e,U,C,hr,he,hU,hCentre,hCont,hZeroSection,hParam,
    ⟨U₀,hCf,hCw,hU₀,rfl,rfl⟩,?_⟩
  intro b hb ξ hξ hJet
  have hv (z : ℂ) (hz : z ∈ d₀.val.surface) : ξ z ∈ ball (0 : Fibre) r := by
    have h := (hAt b hb ⟨z,hz⟩).2
    rwa [hRead b.1 ξ hξ hJet ⟨z,hz⟩] at h
  refine ⟨hv,?_⟩
  rw [← (polygonSurfaceLpEquiv (V := Fibre) (Sₐ) d₀.val p).symm_apply_apply (C b)]
  apply polygonSurfaceLpEquiv_symm_ae (Sₐ) d₀.val p
  have hAfter := polygonSpatialSection_surface_ae (Sₐ) d₀.val p F bg read' window cf cw U₁
    hCf.continuousOn hCw.continuousOn b hb
  have hRaw : (fun z : d₀.val.surface ↦ b.1.val z.val) =ᵐ[μ] fun z ↦ weightedJet (Sₐ) d₀.val ξ z.val := by
    have h : (b.1.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₐ).measure.restrict d₀.val.surface]
        weightedJet (Sₐ) d₀.val ξ := by rwa [measure_restrict_polygonSurface]
    exact (ae_restrict_iff_subtype (measurableSet_polygonSurface d₀.val)).1 h
  filter_upwards [hAfter,hWindow,hOpen,hRaw] with z hz hzW hzO hzJ
  rw [hz,hzW,hzJ,dite_eq_left (hv z.val z.property)]
  have hPoint := hAt b hb z
  rw [hRead b.1 ξ hξ hJet z, hBackground z, harmonicBlockSourceFeature_apply] at hPoint
  let q := graphPolygonResidualInput hn d₀ δ A b.2 z.val (ξ z.val)
  have hq : q ∈ U₀ ×ˢ ball (0 : Fibre) r := hPoint
  have hf := graphPolygonResidualCoefficients_weighted_eq_native G φ labels hn d₀ δ A P J hJ degree X
    hu hr hG (hParam b hb) hξ hzO hq (e z.val _ (hv z.val z.property)) (he _ _ _)
    χ (hχ b.2 (hParam b hb) z.val hzO)
  have hFeature : reassoc (b.2,bg z + read' b.1 z) = q := by
    rw [graphPolygonSectionBackground_apply,graphPolygonSectionRead_apply,Prod.mk_add_mk,add_zero,zero_add,
      hBackground z,harmonicBlockSourceFeature_apply,hRead b.1 ξ hξ hJet z]
    rfl
  change (Coeff) (reassoc _) (weightedJet (Sₐ) d₀.val ξ z.val) +
    (Window) (reassoc _) ((Sₐ).weight z.val * χ z.val) = _
  rw [hFeature]
  exact hf

/-- A reference solution of the base equation supplies its own compact window and a centred zero. -/
theorem exists_graphPolygonCompletedResidualSection
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (hZero : PerturbedCR (I := Iₛ) (form := form) (d := d₀.val) ((Geom).polygonData n X d₀.val) u)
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
      sectionMap (0,harmonicNormalizedSourceCenter hn d₀) = 0 ∧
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
    exists_harmonicBlockReferenceResidual_window P J hJ degree X hn d₀ δ u hu hZero p
  obtain ⟨r,e,U,C,hr,he,hU,hCentre,hCont,hZeroSection,hParam,hConstruction,hPhysical⟩ :=
    exists_graphPolygonCompletedResidualSection_of_window G φ labels hn d₀ δ A P J hJ degree X p F
      hu χ window hWindow hχ background hBackground read hRead
  obtain ⟨base,hf,hw,hBase,hRegion,hSection⟩ := hConstruction
  exact ⟨r,e,U,C,hr,he,hU,hCentre,hCont,hZeroSection hZero,hParam,
    ⟨base,window,hf,hw,hBase,hRegion,hSection⟩,hPhysical⟩

end JainFirst.NativeInterface.V2
