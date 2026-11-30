module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartFrame
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceBoundary
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes

/-! The actual native graph tube differential, reverse chord flow, and
adapted chart take the original moving trace to a fixed model plane. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Analysis JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  {d : Floer.PolygonDomain n} {u : ℂ → Dart E → UnitSphere}
  (F : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (Floer.V2.decoratedLabels G (labels i)))
  (P : Floer.StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "X" => (D → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Tube" => F.tube G φ labels
local notation "L" j => Floer.V2.decoratedLabels G (labels j)
local notation "B" j => graphBranes G φ (Floer.V2.decoration (labels j))

omit [Fintype V] in
/-- The literal graph fibre differential remains an isomorphism in the
same end coordinates used for the model symbol. -/
theorem graphPolygonEndChartFrame_isInvertible
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) X Fibre ∞)
    (e : ℝ × ℝ → ℂ) (q : ℝ × ℝ)
    (hψ : chordFlow P q.2 0 ((Tube) (e q,0)) ∈ ψ.source)
    (f : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (e q,0)))
    (hf : f.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun a ↦ (Tube) (e q,a)) (0 : Fibre)) :
    (chartFibreFDeriv (polygonEndChartTube P ψ e (Tube)) q 0).IsInvertible := by
  let y := chordFlow P q.2 0 ((Tube) (e q,0))
  let E := chordFlowTangentTransport P (hσ).isNondegenerate y q.2
  let A := partialChartFrame ψ y hψ
  refine ⟨f.trans (E.symm.trans A),?_⟩
  have hT := (F.contMDiff_tube_fibre G φ labels (e q) 0).mdifferentiableAt (by simp)
  rw [chartFibreFDeriv_polygonEndChartTube P (hσ).isNondegenerate ψ e (Tube) q 0 hT hψ,← hf]
  rfl

include hSide in
/-- At any edge point of the original selected chart, the actual native
graph trace maps exactly to the adapted chart's constant plane. -/
theorem graphPolygonEndChartFrame_mem_plane
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) X Fibre ∞)
    (e : ℝ × ℝ → ℂ) (q : ℝ × ℝ) (j : Fin (n+1)) (hw : e q ∈ d.side j)
    (Q : Submodule ℝ Fibre) (hImage : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 q.2 ⁻¹' L j) Q)
    (hψ : chordFlow P q.2 0 ((Tube) (e q,0)) ∈ ψ.source)
    {r : ℝ} (hr : 0 < r)
    (f : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (e q,0)))
    (hf : f.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun a ↦ (Tube) (e q,a)) (0 : Fibre))
    (a : Fibre) :
    chartFibreFDeriv (polygonEndChartTube P ψ e (Tube)) q 0 a ∈ Q ↔
      a ∈ F.planes G φ labels hSide j (e q) := by
  let y := (Tube) (e q,0)
  let v := chordFlow P q.2 0 y
  let E := chordFlowTangentTransport P (hσ).isNondegenerate v q.2
  let A := partialChartFrame ψ v hψ
  let Br := (B j)
  have hB := graphBranes_valid G φ (Floer.V2.decoration (labels j))
  let : IsManifold Br.model ∞ Br.carrier := hB.1
  let : Br.model.Boundaryless := by
    change (B j).model.Boundaryless
    generalize Floer.V2.decoration (labels j) = k
    cases k <;> dsimp [graphBranes] <;> infer_instance
  have hι : (hσ).isNondegenerate.IsLagrangianEmbedding Br.model Br.embedding := hB.2.1
  have hx : y ∈ Br.support := F.tube_mem_side G φ labels hSide hw
    (Submodule.zero_mem (F.planes G φ labels hSide j (e q)))
  have hIm : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 q.2 ⁻¹' range Br.embedding) Q := by
    change ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 q.2 ⁻¹' Br.support) Q
    rw [show Br.support = L j from graphBranes_support G φ (Floer.V2.decoration (labels j))]
    exact hImage
  obtain ⟨b,hb⟩ := hx
  have hbψ : chordFlow P q.2 0 (Br.embedding b) ∈ ψ.source := by rw [hb]; exact hψ
  let a₀ : Fibre := f a
  have hTrace (x : X) (hx : x = Br.embedding b) (hψx : chordFlow P q.2 0 x ∈ ψ.source) :
      partialChartFrame ψ (chordFlow P q.2 0 x) hψx
        ((chordFlowTangentTransport P (hσ).isNondegenerate (chordFlow P q.2 0 x) q.2).symm a₀) ∈ Q ↔
        a₀ ∈ (mfderiv Br.model Iₛ Br.embedding b).range := by
    subst x
    exact polygonEndFlowChartFrame_mem_plane P (hσ) hι b q.2 ψ Q hIm hbψ a₀
  have hTan := tangentAt_iff_mem_tangent Br hι.isEmbedding.injective b hb (f a)
  have hNative := F.tube_frame_boundary G φ labels hSide hw
    (Submodule.zero_mem (F.planes G φ labels hSide j (e q))) (mem_ball_self hr) f hf (f a)
  rw [f.symm_apply_apply] at hNative
  have hT := (F.contMDiff_tube_fibre G φ labels (e q) 0).mdifferentiableAt (by simp)
  rw [chartFibreFDeriv_polygonEndChartTube P (hσ).isNondegenerate ψ e (Tube) q 0 hT hψ,← hf]
  change A (E.symm (f a)) ∈ Q ↔ _
  refine (?_ : A (E.symm (f a)) ∈ Q ↔ (f a) ∈ (mfderiv Br.model Iₛ Br.embedding b).range).trans
    (hTan.symm.trans hNative.symm)
  exact hTrace y hb.symm hψ

end JainFirst.Floer.V4
