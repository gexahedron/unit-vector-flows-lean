module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceBoundary
public import JainFirst.NativeInterface.PolygonValueRepresentative
public import JainFirst.NativeInterface.PolygonReadoutBoundary
public import JainFirst.NativeInterface.PolygonValueTube

/-! The actual graph polygon fibre with the literal weighted displacement
completion. Every regional map has the original labelled boundary values
and its genuine inverse vertical frame reads the exact brane tangent. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal

namespace JainFirst.Floer.V4.GraphPolygonReferenceField

open JainFirst.NativeInterface JainFirst.NativeInterface.V2 Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : PolygonDomain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (V2.decoratedLabels G (labels i)))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" i => NativeInterface.V2.graphBranes G φ (V2.decoration (labels i))
local notation "Planes" => planes G φ labels A hSide

/-- The actual reference rotation tube on the original weighted completion. -/
theorem exists_polygonValueTube {form : SmoothTwoForm Iₛ P}
    (Q : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
    {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds Q S δ)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u d.surface) :
    ∃ T : PolygonValueTube (I := Iₛ) d S Planes (p : ℝ≥0∞),
      T.tube = A.tube G φ labels ∧
      ∃ C : ℝ, 0 < C ∧ ∀ w v (hv : v ∈ ball (0 : Fibre) T.radius) (a : Fibre),
        ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (T.vertical w v hv a)‖ ≤ C * ‖a‖ ∧
        ‖a‖ ≤ C * ‖tangentSpaceCastModel Iₛ (T.tube (w, v)) (T.vertical w v hv a)‖ := by
  obtain ⟨r, C, hr, hC₀, hInj, e, he, hNorm⟩ := A.exists_tube_radius G φ labels
  obtain ⟨read, hRead⟩ := exists_polygonValueRepresentative Q hS hδ hC hp Planes
  refine ⟨⟨r, hr, read, hRead, A.tube G φ labels, A.contMDiffOn_tube G φ labels hu,
    A.contMDiff_tube_fibre G φ labels, fun w _ ↦ hInj w, e, he⟩, rfl, C, hC₀, hNorm⟩

variable {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : PolygonValueTube (I := sphereProductModel (Dart E)) d S (planes G φ labels A hSide) p}
  (hTube : T.tube = A.tube G φ labels)

local notation "W" => PolygonW1p S d (planes G φ labels A hSide) p

include hTube in
/-- Every completed value on each actual side maps into the native brane. -/
theorem polygonValueTube_map_mem_side (v : W) {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i) :
    T.map v w ∈ (B i).support := by
  have hws : w ∈ d.surface := by
    have h : w ∈ ⋃ j, d.side j := mem_iUnion.2 ⟨i, hw⟩
    rw [DiscBoundaryExpansion.originalSides_partition d] at h
    exact h.1
  have hv : T.valueAt v w ∈ Planes i w := by
    rw [T.valueAt_eq hws]
    exact polygonValueRepresentative_mem_plane T.read T.read_realizes v i hw hws
  rw [PolygonValueTube.map, hTube]
  exact tube_mem_side G φ labels A hSide hw hv

include hTube in
/-- The completed polygon's geometric frame gives the actual curved brane
planes at every regional value. -/
theorem polygonValueTube_boundaryFrame {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {b : W × Q} (hb : b ∈ T.region U) :
    BoundaryFrameRealization (d := d) (fun i ↦ B i) (T.map b.1) (T.frame b.1) Planes := by
  intro i w hw a
  have hws : w ∈ d.surface := by
    have h : w ∈ ⋃ j, d.side j := mem_iUnion.2 ⟨i, hw⟩
    rw [DiscBoundaryExpansion.originalSides_partition d] at h
    exact h.1
  let v := T.valueAt b.1 w
  have hv : v ∈ Planes i w := by
    dsimp only [v]
    rw [T.valueAt_eq hws]
    exact polygonValueRepresentative_mem_plane T.read T.read_realizes b.1 i hw hws
  have hvball : v ∈ ball (0 : Fibre) T.radius := T.valueAt_ball hb hws
  let e := T.vertical w v hvball
  have ht (q : Fibre) : T.tube (w, q) = A.tube G φ labels (w, q) :=
    congrFun hTube (w, q)
  have hMap : T.map b.1 w = A.tube G φ labels (w, v) := ht v
  have he : e.toContinuousLinearMap =
      mfderiv 𝓘(ℝ, Fibre) Iₛ (fun q ↦ A.tube G φ labels (w, q)) v := by
    rw [show (fun q ↦ A.tube G φ labels (w, q)) = (fun q ↦ T.tube (w, q)) from
      (funext ht).symm]
    exact T.vertical_eq w v hvball
  have hm := tube_frame_boundary G φ labels A hSide hw hv hvball
    (show Fibre ≃L[ℝ] TangentSpace Iₛ (A.tube G φ labels (w, v)) from e) he (show Fibre from a)
  rw [T.frame_eq hvball]
  exact hm.trans (congrArg (fun y : P ↦ (B i).TangentAt y (show Fibre from a)) hMap.symm).to_iff

end JainFirst.Floer.V4.GraphPolygonReferenceField
