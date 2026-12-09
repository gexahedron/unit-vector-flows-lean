module

public import JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
public import JainFirst.NativeInterface.PolygonValueTube
public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.NativeInterface.V2.GraphPolygonSectionFeatures
import all JainFirst.NativeInterface.PolygonValueTube

/-! The actual closed feature range protects the uniform tube radius. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4

variable {E : Type} [Fintype E] {n : ℕ}
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n+1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "TJet" => (Z × (Z × Z))
local notation "Base" => ((B × ℂ) × TJet)
local notation "Feature" => ((ℂ × TJet) × Fibre)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "W" => PolygonW1p (Sₐ) d₀.val F p
local notation "reassoc" => graphPolygonSectionReassociate (E := E) (n := n)
local notation "bg" j => graphPolygonSectionBackground (E := E) hn d₀ j
local notation "readV" => graphPolygonSectionRead hn d₀ δ p F T.read

theorem norm_read_lt_of_mem_graphPolygonSpatialRegion (j : d₀.val.surface →ᵇ TJet)
    {U : Set Base} {r : ℝ} {b : (W) × B}
    (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV)
      ((reassoc) ⁻¹' (U ×ˢ ball (0 : Fibre) r))) : ‖T.read b.1‖ < r := by
  let f := relativeJetFeatures (bg j) (readV) b
  let K := closure (range f)
  let u : d₀.val.surface := ⟨0,DiscBoundaryExpansion.openDisc_subset_surface d₀.val (mem_ball_self zero_lt_one)⟩
  have hK : IsCompact K := f.isBounded_range.isCompact_closure
  have hKn : K.Nonempty := ⟨f u,subset_closure (mem_range_self u)⟩
  let v (x : B × Feature) : ℝ := ‖x.2.2‖
  have hv : Continuous v := (continuous_snd.comp continuous_snd).norm
  obtain ⟨a,ha,hMax⟩ := hK.exists_isMaxOn hKn hv.continuousOn
  have hRa : ‖a.2.2‖ < r := by
    have h := (hb ha).2
    change a.2.2 ∈ ball (0 : Fibre) r at h
    simpa only [mem_ball,dist_zero_right] using h
  have hSup : ‖T.read b.1‖ ≤ ‖a.2.2‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (fun w ↦ ?_)
    have hw : (f w).2.2 = T.read b.1 w := by
      rw [show f w = _ from relativeJetFeatures_apply (bg j) (readV) b w]
      rw [graphPolygonSectionBackground_apply, graphPolygonSectionRead_apply]
      simp
    rw [← hw]
    exact hMax (subset_closure (mem_range_self w))
  exact hSup.trans_lt hRa

theorem graphPolygonSpatialRegion_subset_tubeRegion (j : d₀.val.surface →ᵇ TJet)
    {U : Set Base} {r : ℝ} (hr : r ≤ T.radius) {V : Set B}
    (hV : MapsTo (fun a : Base ↦ a.1.1) U V) :
    polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV) ((reassoc) ⁻¹' (U ×ˢ ball (0 : Fibre) r)) ⊆
      T.region V := by
  intro b hb
  let w : d₀.val.surface := ⟨0,DiscBoundaryExpansion.openDisc_subset_surface d₀.val (mem_ball_self zero_lt_one)⟩
  refine ⟨(norm_read_lt_of_mem_graphPolygonSpatialRegion hn d₀ δ T j hb).trans_le hr,?_⟩
  have h := hb (subset_closure (mem_range_self w))
  exact hV h.1

theorem graphPolygonResidualInput_valueAt_mem
    {u : ℂ → D → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
    (j : d₀.val.surface →ᵇ TJet)
    (hJet : ∀ w : d₀.val.surface, j w = polygonFeatureFirstJet d₀.val (Sₐ) A.features w.val)
    {U : Set Base} {r : ℝ} {b : (W) × B}
    (hb : b ∈ polygonSpatialRegion (Sₐ) d₀.val p F (bg j) (readV)
      ((reassoc) ⁻¹' (U ×ˢ ball (0 : Fibre) r)))
    {w : ℂ} (hw : w ∈ d₀.val.surface) :
    graphPolygonResidualInput hn d₀ δ A b.2 w (T.valueAt b.1 w) ∈ U ×ˢ ball 0 r := by
  let z : d₀.val.surface := ⟨w,hw⟩
  have h := hb (subset_closure (mem_range_self z))
  change (reassoc) (relativeJetFeatures (bg j) (readV) b z) ∈ U ×ˢ ball 0 r at h
  rw [relativeJetFeatures_apply,graphPolygonSectionBackground_apply,graphPolygonSectionRead_apply,
    Prod.mk_add_mk,add_zero,zero_add] at h
  change (((b.2, harmonicBlockSourceFeature hn d₀ z),j z), T.read b.1 z) ∈ U ×ˢ ball 0 r at h
  rwa [harmonicBlockSourceFeature_apply,hJet z,← T.valueAt_eq hw] at h

end JainFirst.NativeInterface.V2
