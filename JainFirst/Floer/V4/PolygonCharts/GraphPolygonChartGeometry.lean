module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonValueTube
public import JainFirst.NativeInterface.PolygonValueTubeFrame
public import JainFirst.NativeInterface.PolygonTrace

/-! The original weighted polygon chart acquires its geometric
realization from the actual graph fibre, including true tangent
sections, pointwise variations and all prescribed traces. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4.GraphPolygonReferenceField

open JainFirst.NativeInterface JainFirst.NativeInterface.V2 Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : PolygonDomain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (V2.decoratedLabels G (labels i)))
  {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d S (planes G φ labels A hSide) p}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" i => NativeInterface.V2.graphBranes G φ (V2.decoration (labels i))
local notation "Planes" => planes G φ labels A hSide
local notation "W" => PolygonW1p S d (planes G φ labels A hSide) p
local notation "Params" => (Fin (n - 2) → ℝ)

/-- The graph target part supplies the complete native SobolevRealization
on every smooth-core state, using the same cylindrical norm and actual frame. -/
theorem polygonValueTube_sobolevRealization (hTube : T.tube = A.tube G φ labels)
    {form : SmoothTwoForm Iₛ P} (Q : Perturbation (form := form) d)
    {δ gap : ℝ} (hp : AdmissibleExponent p) (hWeight : AdmissibleWeight δ gap)
    (hS : S.Valid d) (hC : CylindricalOnEnds Q S δ)
    {C : ℝ} (hCpos : 0 < C)
    (hN : ∀ w v (hv : v ∈ ball (0 : Fibre) T.radius) (a : Fibre),
      ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (T.vertical w v hv a)‖ ≤ C * ‖a‖ ∧
      ‖a‖ ≤ C * ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (T.vertical w v hv a)‖)
    {U : Set Params} {b : W × Params} (hb : b ∈ T.core U) :
    SobolevRealization Q S δ gap p (fun i ↦ B i) (T.map b.1) (T.frame b.1) Planes := by
  obtain ⟨ξ, hξ, hj⟩ := T.core_has_rawJet hb
  refine ⟨hp, hWeight, hS, hC, polygonValueTube_boundaryFrame G φ labels A hSide hTube hb.1,
    T.contMDiffOn_map_of_smooth_value b.1 ξ hξ hj, ⟨C, hCpos, ?_⟩, ?_⟩
  · intro w hw a
    let v := T.valueAt b.1 w
    have hv : v ∈ ball (0 : Fibre) T.radius := T.valueAt_ball hb.1 hw
    let e := T.vertical w v hv
    rw [T.frame_eq hv]
    have h := hN w v hv (e.symm a)
    change ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (e (e.symm a))‖ ≤ C * ‖e.symm a‖ ∧
      ‖e.symm a‖ ≤ C * ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (e (e.symm a))‖ at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact ⟨h.2, h.1⟩
  · intro η hη
    exact T.contMDiffOn_frame_symm_apply hb.1 ξ η hξ hη hj

/-- The native smooth-core map variation uses the actual inverse vertical
frame and the exact represented displacement. -/
theorem polygonValueTube_variationRealization (U : Set Params) :
    VariationRealization (I := Iₛ) S Planes p (ContinuousLinearEquiv.refl ℝ (↥W × Params))
      (T.region U) (T.core U) (fun b ↦ T.map b.1) (fun b ↦ T.frame b.1) := by
  intro b hb ξ v hξ hj w hw
  exact T.hasMFDerivAt_map_direction hb.2 v ξ hξ hj hw

end JainFirst.Floer.V4.GraphPolygonReferenceField
