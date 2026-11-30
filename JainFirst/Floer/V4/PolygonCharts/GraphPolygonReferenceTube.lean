module

public import JainFirst.Floer.V4.PolygonCharts.PolygonProductTransport
public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipSides
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform

/-! The actual graph polygon tube along a smooth reference map with native
uniform chord ends. Side weights are obtained on its clipped source, and
the true finite rotation field is used at every punctured surface point. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface.V2.MarkedAffineSplice Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {E : Type} [Fintype E] {n : ℕ} {d : PolygonDomain n}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Weights" => (Fin (n + 1) → ℝ)
local notation "Q" => ((Fin (n + 1) → Set.Icc (0 : ℝ) 1) × (D → SO₃))

/-- Real finite feature fields behind the reference graph polygon tube. -/
structure GraphPolygonReferenceField (d : PolygonDomain n) (u : ℂ → P) where
  /-- Smooth genuine rotation transport of the reference map. -/
  transport : PolygonProductTransport d u
  /-- Side weights defined on the original source plane. -/
  weights : ℂ → Fin (n + 1) → ℝ
  /-- Smoothness across the punctured closed surface. -/
  smooth : ContDiffOn ℝ ∞ weights d.surface
  /-- All coefficients stay in a common compact parameter set. -/
  bounded : ∀ w i, weights w i ∈ Icc (0 : ℝ) 1
  /-- On each labelled side the corresponding actual tube is selected. -/
  onSide : ∀ i w, w ∈ d.side i → weights w i = 1 ∧ ∀ j, j ≠ i → weights w j = 0

/-- Construct the actual reference fields from clipping and finite rotations. -/
theorem exists_graphPolygonReferenceField {hn : 1 ≤ n}
    (R : AffineEndRadii d hn) (u : ℂ → P)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u d.surface)
    (ends : Fin (n + 1) → C(ChordInterval, P))
    (hEnd : ∀ i, TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ u ((R.chart i).toFun (s, t)))
      (ends i) (endFilter (decide (i = 0))) univ) :
    Nonempty (GraphPolygonReferenceField d u) := by
  obtain ⟨T⟩ := exists_polygonProductTransport R u hu ends hEnd
  obtain ⟨K, hK, hKd, hClip⟩ := R.exists_compact_clippedSource (cutoff := 0) le_rfl
  obtain ⟨weight, hWeight, hSide⟩ := DiscBoundaryExpansion.exists_originalSideWeights d hK hKd
  refine ⟨⟨T, fun w i ↦ weight i (R.clippedSource 0 w), ?_,
    fun w i ↦ (hWeight i).2 (mem_range_self _), ?_⟩⟩
  · exact contDiffOn_pi.2 fun i ↦ (hWeight i).1.comp_contDiffOn
      (fun _ hw ↦ (R.clippedSource_contDiffAt 0 hw).contDiffWithinAt)
  · intro i w hw
    have hws : w ∈ d.surface := by
      have h : w ∈ ⋃ j, d.side j := mem_iUnion.2 ⟨i, hw⟩
      rw [DiscBoundaryExpansion.originalSides_partition d] at h
      exact h.1
    exact hSide i _ ⟨hClip hws, R.clippedSource_mapsTo_side le_rfl i hw⟩

namespace GraphPolygonReferenceField

variable {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)

/-- The actual pointwise parameters in the compact finite family. -/
def parameters (w : ℂ) : Q :=
  (fun i ↦ ⟨A.weights w i, A.bounded w i⟩, A.transport.rotation w)

/-- Smooth feature map on the original source, with bounded compact range. -/
def features (w : ℂ) : Weights × Rot :=
  graphPolygonRotationParameters (A.parameters w)

theorem contDiffOn_features : ContDiffOn ℝ ∞ A.features d.surface :=
  A.smooth.prodMk A.transport.smooth

theorem features_range_subset : range A.features ⊆ range
    (graphPolygonRotationParameters : C(Q, Weights × Rot)) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨A.parameters w, rfl⟩

variable {V : Type} (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option V2.Label)

/-- The actual jointly spatial target tube around the original polygon. -/
def tube (b : ℂ × Fibre) : P :=
  graphPolygonRotatedTube G φ labels (u 0) (A.parameters b.1) b.2

theorem tube_zero {w : ℂ} (hw : w ∈ d.surface) :
    A.tube G φ labels (w, 0) = u w :=
  (graphPolygonRotatedTube_zero G φ labels (u 0) (A.parameters w)).trans
    (A.transport.rotation_base_eq w hw)

theorem transportAmbient_eq_tube (w : ℂ) :
    (fun v ↦ graphPolygonTransportAmbient G φ labels (u 0) (A.features w, v)) =
      sphereProductInclusion D ∘ (fun v ↦ A.tube G φ labels (w, v)) :=
  graphPolygonTransportAmbient_eq_rotatedTube G φ labels (u 0) (A.parameters w)

theorem contMDiff_tube_fibre (w : ℂ) :
    ContMDiff 𝓘(ℝ, Fibre) Iₛ ∞ (fun v ↦ A.tube G φ labels (w, v)) :=
  contMDiff_graphPolygonRotatedTube G φ labels (u 0) (A.parameters w)

theorem contMDiffOn_tube (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u d.surface) :
    ContMDiffOn 𝓘(ℝ, ℂ × Fibre) Iₛ ∞ (A.tube G φ labels) (d.surface ×ˢ univ) := by
  let S : Set (ℂ × Fibre) := d.surface ×ˢ univ
  have hfst : MapsTo (Prod.fst : ℂ × Fibre → ℂ) S d.surface := fun _ h ↦ h.1
  have hw := A.smooth.comp contDiffOn_fst hfst
  have hRot := A.transport.smooth.comp contDiffOn_fst hfst
  have hx := hu.comp (contDiffOn_fst : ContDiffOn ℝ ∞ (Prod.fst : ℂ × Fibre → ℂ) S).contMDiffOn hfst
  have hv := (contDiff_graphPolygonRotatedDirection (k := ∞) (u 0)).comp_contDiffOn
    (hRot.prodMk contDiffOn_snd)
  have h := (contMDiff_graphPolygonRawTube G φ labels).comp_contMDiffOn
    (hw.contMDiffOn.prodMk (hx.prodMk hv.contMDiffOn))
  apply h.congr
  intro q hq
  have hBase := A.transport.rotation_base_eq q.1 hq.1
  change graphPolygonRotatedTube G φ labels (u 0) (A.parameters q.1) q.2 =
    graphPolygonRawTube G φ labels (A.weights q.1) (u q.1)
      (graphPolygonRotatedDirection (u 0) (fun j ↦ (A.transport.rotation q.1 j : M₃)) q.2)
  rw [graphPolygonRotatedDirection_eq, ← hBase]
  rfl

/-- Actual uniform fibre ball and differential isomorphisms on the entire
original punctured source. -/
theorem exists_tube_radius :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ w, InjOn (fun v ↦ A.tube G φ labels (w, v)) (ball 0 r)) ∧
      ∃ e : ∀ w v, v ∈ ball (0 : Fibre) r → Fibre ≃L[ℝ] TangentSpace Iₛ (A.tube G φ labels (w, v)),
        (∀ w v (hv : v ∈ ball 0 r), (e w v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ A.tube G φ labels (w, a)) v) ∧
        ∀ w v (hv : v ∈ ball 0 r) (a : Fibre),
          ‖tangentSpaceCastModel Iₛ (A.tube G φ labels (w, v)) (e w v hv a)‖ ≤ C * ‖a‖ ∧
          ‖a‖ ≤ C * ‖tangentSpaceCastModel Iₛ (A.tube G φ labels (w, v)) (e w v hv a)‖ := by
  obtain ⟨r, C, hr, hC, hi, e, he, hN⟩ := exists_graphPolygonRotatedTube_radius G φ labels (u 0)
  exact ⟨r, C, hr, hC, fun w ↦ hi (A.parameters w), fun w ↦ e (A.parameters w),
    fun w ↦ he (A.parameters w), fun w ↦ hN (A.parameters w)⟩

end GraphPolygonReferenceField
end JainFirst.Floer.V4
