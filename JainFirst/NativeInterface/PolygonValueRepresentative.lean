module

public import JainFirst.NativeInterface.PolygonWeightedValueBound
public import JainFirst.NativeInterface.PolygonSmoothCore
import Mathlib.Analysis.Normed.Operator.Extend

/-! Bounded continuous value readout of the literal polygon completion.
It agrees with every smooth weighted raw-jet representative. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds D S δ)
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
  (F : Fin (n + 1) → ℂ → Submodule ℝ V)

local notation "W" => PolygonW1p S d F (p : ℝ≥0∞)
local notation "Raw" => Lp (V × V × V) (p : ℝ≥0∞) S.measure
local notation "DomainSurface" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "Core" => polygonSmoothRepresented S d F (p : ℝ≥0∞)

include D hS hδ hC hp in
private theorem exists_polygon_representedValue_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℂ → V) (v : Raw),
      ContDiffOn ℝ ∞ ξ d.surface →
      (v : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ →
      ∀ w ∈ d.surface, ‖ξ w‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC₀⟩ := exists_enorm_le_polygon_weightedJet (V := V) D hS hδ hC hp
  refine ⟨C, C.property, fun ξ v hξ hrepr w hw ↦ ?_⟩
  have hM := (Lp.aestronglyMeasurable v).congr hrepr
  have hb := hC₀ (hξ.of_le (by simp)) hM w hw
  rw [eLpNorm_congr_ae hrepr.symm, ← Lp.eNorm_def v] at hb
  have hfin : (C : ℝ≥0∞) * ‖v‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top
  have h := ENNReal.toReal_mono hfin hb
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using h

private def polygonRepresentedValue : Core →ₗ[ℝ] (DomainSurface →ᵇ V) where
  toFun a := by
    let C := Classical.choose (exists_polygon_representedValue_bound (V := V) D hS hδ hC hp)
    have hB := (Classical.choose_spec (exists_polygon_representedValue_bound (V := V) D hS hδ hC hp)).2
    exact BoundedContinuousFunction.ofNormedAddCommGroup (fun w ↦ a.val.1 w.val)
      a.property.1.continuousOn.domRestrict (C * ‖a.val.2.val‖)
      (fun w ↦ hB a.val.1 a.val.2.val a.property.1 a.property.2 w.val w.property)
  map_add' a b := by ext w; rfl
  map_smul' c a := by ext w; rfl

private theorem polygonRepresentedValue_apply (a : Core) (w : DomainSurface) :
    polygonRepresentedValue D hS hδ hC hp F a w = a.val.1 w.val := rfl

private theorem exists_norm_polygonRepresentedValue_le :
    ∃ C : ℝ, ∀ a : Core,
      ‖polygonRepresentedValue D hS hδ hC hp F a‖ ≤
        C * ‖polygonRepresentedInclusion S d F (p : ℝ≥0∞) a‖ := by
  obtain ⟨C, hC₀, hB⟩ := exists_polygon_representedValue_bound (V := V) D hS hδ hC hp
  refine ⟨C, fun a ↦ (BoundedContinuousFunction.norm_le (mul_nonneg hC₀ (norm_nonneg _))).2
    fun w ↦ ?_⟩
  rw [polygonRepresentedValue_apply]
  exact hB a.val.1 a.val.2.val a.property.1 a.property.2 w.val w.property

private def completedPolygonRepresentative : W →L[ℝ] (DomainSurface →ᵇ V) :=
  (polygonRepresentedValue D hS hδ hC hp F).extendOfNorm (E := Core) (Eₗ := W)
    (polygonRepresentedInclusion S d F (p : ℝ≥0∞))

private theorem completedPolygonRepresentative_realizes (ξ : ℂ → V) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hreal : (v.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ)
    (w : DomainSurface) :
    completedPolygonRepresentative D hS hδ hC hp F v w = ξ w.val := by
  let a : Core := ⟨(ξ, v), hξ, hreal⟩
  have he := LinearMap.extendOfNorm_eq
    (f := polygonRepresentedValue D hS hδ hC hp F)
    (e := polygonRepresentedInclusion S d F (p : ℝ≥0∞))
    (denseRange_polygonRepresentedInclusion S d F (p : ℝ≥0∞))
    (exists_norm_polygonRepresentedValue_le D hS hδ hC hp F) a
  exact (congrArg (fun f : DomainSurface →ᵇ V ↦ f w) he).trans
    (polygonRepresentedValue_apply D hS hδ hC hp F a w)

include D hS hδ hC hp in
/-- The actual completed weighted polygon jet has a bounded linear
continuous representative on its original punctured closed source. -/
theorem exists_polygonValueRepresentative :
    ∃ read : W →L[ℝ] (DomainSurface →ᵇ V),
      ∀ (ξ : ℂ → V) (v : W), ContDiffOn ℝ ∞ ξ d.surface →
        (v.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ →
        ∀ w : DomainSurface, read v w = ξ w.val :=
  ⟨completedPolygonRepresentative D hS hδ hC hp F,
    completedPolygonRepresentative_realizes D hS hδ hC hp F⟩

end JainFirst.NativeInterface
