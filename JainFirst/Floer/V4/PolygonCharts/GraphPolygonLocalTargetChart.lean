module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.NativeInterface.PolygonLocalFibreInverse
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Exact smooth inverse coordinates of the actual graph polygon tube at
arbitrary points of its fibre ball, including points over a labelled side. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {n : ℕ} (labels : Fin (n + 1) → Option V2.Label)
  {d : PolygonDomain n} {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n + 1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "i" => sphereProductInclusion D
local notation "ν" => sphereProductNormalize D
local notation "Chart" => PartialDiffeomorph Iₛ 𝓘(ℝ, Y) (D → UnitSphere) Y ∞
local notation "Yraw" => graphPolygonTransportAmbient G φ labels (u 0)
local notation "Tube" => A.tube G φ labels

@[expose] def graphPolygonTargetChartDomain
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
    (ψ : Chart) (x₀ : D → UnitSphere) : Set (Z × Fibre) :=
  graphPolygonTransportAmbient G φ labels x₀ ⁻¹'
    ((sphereProductAmbientOpen D : Set (D → Vec3)) ∩ (ν) ⁻¹' ψ.source)

@[expose] def graphPolygonTargetChartRead
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
    (ψ : Chart) (x₀ : D → UnitSphere) (q : Z × Fibre) : Y :=
  ψ (ν (graphPolygonTransportAmbient G φ labels x₀ q))

theorem isOpen_graphPolygonTargetChartDomain (ψ : Chart) (x₀ : D → UnitSphere) :
    IsOpen (graphPolygonTargetChartDomain (Y := Y) G φ labels ψ x₀) :=
  ((contMDiffOn_sphereProductNormalize D).continuousOn.isOpen_inter_preimage
    (sphereProductAmbientOpen D).isOpen ψ.open_source).preimage
    (contDiff_graphPolygonTransportAmbient G φ labels x₀).continuous

theorem contDiffOn_graphPolygonTargetChartRead (ψ : Chart) (x₀ : D → UnitSphere) :
    ContDiffOn ℝ ∞ (graphPolygonTargetChartRead (Y := Y) G φ labels ψ x₀)
      (graphPolygonTargetChartDomain (Y := Y) G φ labels ψ x₀) := by
  exact ((ψ.contMDiffOn.comp ((contMDiffOn_sphereProductNormalize D).mono inter_subset_left)
    (fun _ h ↦ h.2)).comp (contDiff_graphPolygonTransportAmbient G φ labels x₀).contMDiff.contMDiffOn
    (fun _ h ↦ h)).contDiffOn

theorem graphPolygonTargetChartRead_eq (ψ : Chart) (w : ℂ) (v : Fibre) :
    graphPolygonTargetChartRead G φ labels ψ (u 0) (A.features w, v) = ψ ((Tube) (w,v)) := by
  unfold graphPolygonTargetChartRead
  rw [congrFun (A.transportAmbient_eq_tube G φ labels w) v, Function.comp_apply,
    sphereProductNormalize_inclusion]

theorem graphPolygonTargetChartDomain_mem (ψ : Chart) {w : ℂ} {v : Fibre} (h : (Tube) (w,v) ∈ ψ.source) :
    (A.features w, v) ∈ graphPolygonTargetChartDomain G φ labels ψ (u 0) := by
  change (Yraw) (A.features w,v) ∈ (sphereProductAmbientOpen D : Set (D → Vec3)) ∩ (ν) ⁻¹' ψ.source
  rw [congrFun (A.transportAmbient_eq_tube G φ labels w) v, Function.comp_apply]
  exact ⟨sphereProductInclusion_mem_ambientOpen D _, by simpa only [mem_preimage,
    sphereProductNormalize_inclusion] using h⟩

theorem fderiv_graphPolygonTargetChartRead_vertical (ψ : Chart) {w : ℂ} {x : Fibre}
    (hy : (Tube) (w,x) ∈ ψ.source) (v : Fibre) :
    fderiv ℝ (graphPolygonTargetChartRead G φ labels ψ (u 0)) (A.features w,x) (0,v) =
      mfderiv Iₛ 𝓘(ℝ, Y) ψ ((Tube) (w,x))
        (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ (Tube) (w,a)) x v) := by
  let f := graphPolygonTargetChartRead G φ labels ψ (u 0)
  have hdom := graphPolygonTargetChartDomain_mem G φ labels A ψ hy
  have hf := ((contDiffOn_graphPolygonTargetChartRead G φ labels ψ (u 0) _ hdom).contDiffAt
    ((isOpen_graphPolygonTargetChartDomain G φ labels ψ (u 0)).mem_nhds hdom)).differentiableAt (by simp)
  have h₁ := hasFDerivAt_fiberDerivative f (p := (A.features w,x)) hf
  have ht := (A.contMDiff_tube_fibre G φ labels w).mdifferentiableAt (x := x) (by simp)
  have hψ := ψ.mdifferentiableAt (by simp) hy
  have hcomp := (hψ.hasMFDerivAt.comp x ht.hasMFDerivAt).hasFDerivAt
  have he : (fun a ↦ f (A.features w,a)) = ψ ∘ (fun a ↦ (Tube) (w,a)) :=
    funext fun a ↦ graphPolygonTargetChartRead_eq G φ labels A ψ w a
  rw [he] at h₁
  exact DFunLike.congr_fun (h₁.unique hcomp) v

/-- The actual target chart and the polygon's finite tube features provide
joint smooth local fibre inversion at every genuine state of the tube. -/
theorem exists_graphPolygonTargetChartInverse (ψ : Chart) {w : ℂ} {x : Fibre}
    (hy : (Tube) (w,x) ∈ ψ.source)
    (L : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,x)))
    (hL : L.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ (Tube) (w,a)) x) :
    ∃ e : OpenPartialHomeomorph (Z × Fibre) (Z × Y), (A.features w,x) ∈ e.source ∧
      (∀ w v, e (A.features w, v) = (A.features w, ψ ((Tube) (w,v)))) ∧
      (∀ q, e q = (q.1, graphPolygonTargetChartRead G φ labels ψ (u 0) q)) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let Lψ := partialChartFrame ψ ((Tube) (w,x)) hy
  have hψ := partialChartFrame_toContinuousLinearMap ψ ((Tube) (w,x)) hy
  obtain ⟨e,he,hMap,hSmooth⟩ := exists_fibreCoordinateLocalInverse
    (isOpen_graphPolygonTargetChartDomain G φ labels ψ (u 0))
    (contDiffOn_graphPolygonTargetChartRead G φ labels ψ (u 0))
    (graphPolygonTargetChartDomain_mem G φ labels A ψ hy) (L.trans Lψ) (by
      intro v
      rw [fderiv_graphPolygonTargetChartRead_vertical G φ labels A ψ hy v, ← hψ, ← hL]
      rfl)
  exact ⟨e,he,fun a v ↦ (hMap (A.features a,v)).trans
    (Prod.ext rfl (graphPolygonTargetChartRead_eq G φ labels A ψ a v)),hMap,hSmooth⟩

end JainFirst.Floer.V4
