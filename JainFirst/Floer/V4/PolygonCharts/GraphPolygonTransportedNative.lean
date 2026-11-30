module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTransportedEnergy
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeEndLimit
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonValueTube
public import JainFirst.NativeInterface.PolygonClassicalJet
import all JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! A smooth completed zero represented by the genuine graph tube is a
native finite-energy polygon with exactly the reference ends. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator NNReal Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.PolygonEndLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E O : Type} [Fintype V] [Fintype E] {n : ℕ} {d d' : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  {L : O → Set (Dart E → UnitSphere)} (F : FloerGeometry (form := sphereProductForm (Dart E)) L)
  (X : Fin (n+1) → O) (Q : PolygonData d (sphereProductForm (Dart E)))
  {ends : Fin (n+1) → C(ChordInterval,Dart E → UnitSphere)}
  (u : Polygon Q (fun i ↦ Floer.V2.decoratedLabels G (labels i)) ends)
  (A : GraphPolygonReferenceField d u.toFun)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Point" => (ℝ × ℝ)
local notation "Planes" => GraphPolygonReferenceField.planes G φ labels A u.onSide
local notation "Q'" => FloerGeometry.polygonData F n X d'

theorem exists_graphPolygonTransported_native_of_reference
    (hF : F.MatchesEnds) {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hδ : 0 < δ)
    (hC : CylindricalOnEnds Q S δ)
    (background : d.surface →ᵇ (Feature × (Feature × Feature)))
    (hBackground : ∀ w : d.surface, background w = polygonFeatureFirstJet d S A.features w.val)
    (T : PolygonValueTube (I := Iₛ) (M := Target) d S (Planes) 4) (hTube : T.tube = A.tube G φ labels)
    (b : PolygonW1p S d (Planes) 4) (hb : ContDiffOn ℝ ∞ (T.valueAt b) d.surface)
    {σ : ℂ → ℂ} (hσ : ContDiffOn ℝ ∞ σ d'.surface) (hMaps : MapsTo σ d'.surface d.surface)
    (hSide : ∀ i, MapsTo σ (d'.side i) (d.side i))
    (hEnd : ∀ i : Fin (n+1), EqOn (σ ∘ ((Q').endChart i).toFun) (Q.endChart i).toFun
      (endHalfStrip (decide (i = 0))))
    (hRef : ∀ i : Fin (n+1), MemLp (fun z : Point ↦
      fderiv ℝ (sphereProductInclusion D ∘ u.toFun ∘ (Q.endChart i).toFun) z (1,0)) 2
        ((volume : Measure Point).restrict (endInterior i)))
    (hEq : PerturbedCR (Q') (T.map b ∘ σ)) :
    ∃ w : Polygon (Q') (fun i ↦ Floer.V2.decoratedLabels G (labels i)) ends,
      w.toFun = T.map b ∘ σ := by
  let w := T.map b ∘ σ
  let ξ := T.valueAt b
  have hRaw := T.valueAt_rawJet_of_contDiffOn hS b hb
  have hw : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ w d'.surface :=
    (T.contMDiffOn_map_of_smooth_value b ξ hb hRaw).comp hσ.contMDiffOn hMaps
  have hr : ∀ z ∈ d.surface, ‖ξ z‖ ≤ ‖T.read b‖ := by
    intro z hz
    rw [show ξ z = T.read b ⟨z,hz⟩ from T.valueAt_eq hz b]
    exact (T.read b).norm_coe_le_norm ⟨z,hz⟩
  have hEnergy : IntegrableOn ((Q').energyDensity w) openDisc := by
    have he : w = (fun w ↦ A.tube G φ labels (w,ξ w)) ∘ σ := by
      unfold w PolygonValueTube.map
      rw [hTube]
    rw [he]
    exact integrableOn_graphPolygonTransported_energy_of_reference G φ labels A F X
      hF Q hS hδ hC u.smooth background hBackground b hb hRaw (norm_nonneg _) hr hσ hMaps hEnd hRef
        (he ▸ hEq)
  refine ⟨⟨w,hw,?_,hEq,hEnergy,?_⟩,rfl⟩
  · intro i z hz
    have hm := A.polygonValueTube_map_mem_side G φ labels u.onSide hTube b (hSide i hz)
    exact (show (NativeInterface.V2.graphBranes G φ (Floer.V2.decoration (labels i))).support =
      Floer.V2.decoratedLabels G (labels i) from NativeInterface.V2.graphBranes_support G φ _ ) ▸ hm
  · intro i
    let _ : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    refine (tendstoUniformlyOn_graphPolygonTube_end G φ labels A Q hS hδ hC
      (p := (4 : ℝ≥0)) (by norm_num) T hTube b i (ends i) (u.asymptotic i)).congr ?_
    filter_upwards [eventually_mem_endHalfStrip (decide (i = 0))] with s hs t _
    exact congrArg (T.map b) (hEnd i (hs t.val t.property)).symm

end JainFirst.Floer.V4
