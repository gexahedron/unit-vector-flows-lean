module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube

/-! Smooth finite spans of the literal moving trace planes of a graph
polygon, read in its actual centre rotation frame. -/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4.GraphPolygonReferenceField

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2800000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : PolygonDomain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (V2.decoratedLabels G (labels i)))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Target" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Ω" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ,Raw) (sphereProductInclusion D)
local notation "Tube" => graphPolygonTransportAmbient G φ labels (u 0)
local notation "Read" => graphPolygonAmbientRead G φ labels (u 0)
local notation "Axes" i:max => graphCompatibleAxisModule G φ (V2.decoration (labels i))

private def graphPolygonTraceLinear (i : Fin (n+1)) (w : ℂ) : (Axes i) →ₗ[ℝ] Fibre :=
  let q := (A.features w,(0 : Fibre))
  (Read q).toLinearMap.comp ((graphAxisAmbientVelocity (Tube q)).comp (Axes i).subtype)

omit [Fintype V] in
private theorem graphPolygonRead_zero_frame (w : ℂ) (v : Fibre) :
    Read (A.features w,0) (dι (A.rotatedCentre w)
      (graphPolygonRotationTangent (u 0) (A.transport.rotation w) v)) = v := by
  have hVert : fiberDerivative (Tube) (A.features w,0) v = dι (A.rotatedCentre w)
      (graphPolygonRotationTangent (u 0) (A.transport.rotation w) v) := by
    funext j
    apply ofLp_injective (p := 2)
    rw [show A.features w = graphPolygonRotationParameters (A.parameters w) from rfl,
      graphPolygonTransportAmbient_fiberDerivative_zero G φ labels (u 0) (A.parameters w) v j,
      sphereProductInclusion_mfderiv_apply]
    rfl
  obtain ⟨U,r,_,hr,hK,hGuard⟩ := exists_graphPolygonAmbientCoefficientGuard G φ labels (u 0)
  have hA : (A.features w,(0 : Fibre)) ∈ graphPolygonAmbientCoefficientGuard G φ labels (u 0) :=
    hGuard ⟨hK (A.features_range_subset (mem_range_self w)),mem_ball_self hr⟩
  rw [← hVert]
  exact graphPolygonAmbientRead_apply G φ labels (u 0) hA v

private theorem graphPolygonTraceLinear_range {i : Fin (n+1)} {w : ℂ} (hw : w ∈ d.side i) :
    LinearMap.range (graphPolygonTraceLinear G φ labels A i w) = A.planes G φ labels hSide i w := by
  let q := (A.features w,(0 : Fibre))
  let y := A.rotatedCentre w
  let e := graphPolygonRotationTangent (u 0) (A.transport.rotation w)
  let k := V2.decoration (labels i)
  let L := graphPolygonTraceLinear G φ labels A i w
  have hY : (Tube) q = (ι) y := by
    rw [show (Tube) q = (ι) (A.tube G φ labels (w,0)) from
      congrFun (A.transportAmbient_eq_tube G φ labels w) 0]
    exact congrArg (ι) (graphPolygonRotatedTube_zero G φ labels (u 0) (A.parameters w))
  have hApply (η : (Axes i)) : L η = Read q (graphAxisAmbientVelocity ((ι) y) η.val) := by
    change Read q (graphAxisAmbientVelocity (Tube q) η.val) = _
    rw [hY]
  have hR (v : Fibre) : Read q (dι y (e v)) = v := graphPolygonRead_zero_frame G φ labels A w v
  ext v
  rw [A.planes_mem G φ labels hSide hw v]
  change (∃ η, L η = v) ↔ (graphBranes G φ k).TangentAt y (e v)
  rw [graphTangentAt_iff_exists_compatible_axis G φ k y (A.rotatedCentre_support G φ labels hSide hw)]
  constructor
  · rintro ⟨η,rfl⟩
    let a : Raw := fun j ↦ toLp 2 (η.val j)
    let v₀ := (Ω).hamiltonianVectorField (sphereProductHeight a) y
    have hv₀ : graphAxisAmbientVelocity ((ι) y) η.val = dι y v₀ :=
      (graphAxisAmbientVelocity_eq_heightField _ _).trans (spatialAmbientHeightField_eq D a y)
    have hL : L η = e.symm v₀ := by
      rw [hApply,hv₀]
      exact (congrArg (fun z ↦ Read q (dι y z)) (e.apply_symm_apply v₀)).symm.trans (hR _)
    refine ⟨η,?_⟩
    rw [hL,e.apply_symm_apply]
    exact hv₀
  · rintro ⟨η,hη⟩
    exact ⟨η,(hApply η).trans ((congrArg (Read q) hη).trans (hR v))⟩

/-- Smooth motion of a fixed finite family of true graph-brane tangents
spans the exact native trace plane at every point of the indicated side. -/
theorem exists_traceSpan (i : Fin (n+1)) :
    ∃ (m : ℕ) (v : Fin m → ℂ → Fibre),
      (∀ j, ContDiffOn ℝ ∞ (v j) d.surface) ∧
      ∀ w ∈ d.side i, Submodule.span ℝ (range fun j ↦ v j w) = A.planes G φ labels hSide i w := by
  classical
  let b := Module.finBasis ℝ (Axes i)
  let v (j : Fin (finrank ℝ (Axes i))) (w : ℂ) := graphPolygonTraceLinear G φ labels A i w (b j)
  refine ⟨finrank ℝ (Axes i),v,?_,?_⟩
  · intro j
    let a (w : ℂ) := (A.features w,(0 : Fibre))
    have ha : ContDiffOn ℝ ∞ a d.surface := A.contDiffOn_features.prodMk contDiffOn_const
    obtain ⟨U,r,_,hr,hK,hGuard⟩ := exists_graphPolygonAmbientCoefficientGuard G φ labels (u 0)
    have hA : MapsTo a d.surface (graphPolygonAmbientCoefficientGuard G φ labels (u 0)) :=
      fun w _ ↦ hGuard ⟨hK (A.features_range_subset (mem_range_self w)), mem_ball_self hr⟩
    have hRead := (contDiffOn_graphPolygonAmbientRead G φ labels (u 0)).comp ha hA
    let c : Raw := fun k ↦ toLp 2 ((b j).val k)
    have hVel : ContDiffOn ℝ ∞ (fun w ↦ spatialAmbientHeightField D c (Tube (a w))) d.surface :=
      (spatialAmbientHeightField D c).contDiff.comp_contDiffOn
        ((contDiff_graphPolygonTransportAmbient G φ labels (u 0)).comp_contDiffOn ha)
    refine (hRead.clm_apply hVel).congr ?_
    intro w _
    change Read (a w) (graphAxisAmbientVelocity (Tube (a w)) (b j).val) =
      Read (a w) (spatialAmbientHeightField D c (Tube (a w)))
    rw [graphAxisAmbientVelocity_eq_heightField]
  · intro w hw
    let L := graphPolygonTraceLinear G φ labels A i w
    have h := congrArg (Submodule.map L) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp', Submodule.map_top] at h
    exact h.trans (graphPolygonTraceLinear_range G φ labels A hSide hw)

/-- The same finite trace span in any smooth real boundary parameter. -/
theorem exists_traceSpan_comp (i : Fin (n+1)) {U : Set ℝ} {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ ∞ γ U) (hMaps : MapsTo γ U (d.side i)) :
    ∃ (m : ℕ) (v : ℝ → Fin m → Fibre), (∀ j, ContDiffOn ℝ ∞ (fun s ↦ v s j) U) ∧
      ∀ s ∈ U, Submodule.span ℝ (range (v s)) = A.planes G φ labels hSide i (γ s) := by
  obtain ⟨m,v,hv,hP⟩ := exists_traceSpan G φ labels A hSide i
  exact ⟨m,fun s j ↦ v j (γ s),
    fun j ↦ (hv j).comp hγ (fun s hs ↦ d.side_subset_surface i (hMaps hs)),
    fun s hs ↦ hP (γ s) (hMaps hs)⟩

end JainFirst.Floer.V4.GraphPolygonReferenceField
