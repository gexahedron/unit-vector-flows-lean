module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.CompactPlaneImage
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Data

/-!
# Reverse boundary coordinates in a retained spatial tube

The radii depend only on the fixed brane, a common fibre radius, and
the two common physical difference bounds.  The actual tube and trace
plane are introduced afterwards.  The existing native differential
supplies openness of the plane image in the original brane.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBoundaryTraces

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exact nonlinear boundary membership on a fixed coefficient ball,
together with the unique original inverse coordinate of every nearby
physical brane point.  Uniqueness is in the full original tube ball. -/
structure ExactBoundaryCoordinates (f : E → M) (Q : Submodule ℝ E)
    (S : Set M) (nativeRadius radius : ℝ) : Prop where
  trace_iff : ∀ v ∈ ball (0 : E) radius, f v ∈ S ↔ v ∈ Q
  inverse : ∀ y ∈ S, dist y (f 0) < radius →
    ∃ v ∈ (Q : Set E) ∩ ball 0 nativeRadius, f v = y ∧
      ∀ w ∈ ball (0 : E) nativeRadius, f w = y → w = v

omit [FiniteDimensional ℝ E] in
/-- Restriction of a proved coordinate neighbourhood keeps the original
full inverse domain and the same exact inverse. -/
theorem ExactBoundaryCoordinates.mono
    {f : E → M} {Q : Submodule ℝ E} {S : Set M} {nativeRadius r ρ : ℝ}
    (h : ExactBoundaryCoordinates f Q S nativeRadius ρ) (hr : r ≤ ρ) :
    ExactBoundaryCoordinates f Q S nativeRadius r :=
  ⟨fun v hv ↦ h.trace_iff v (ball_subset_ball hr hv),
    fun y hy hNear ↦ h.inverse y hy (hNear.trans_le hr)⟩

omit [FiniteDimensional ℝ E] in
/-- Keep the same inverse of the same fibre map when using smaller
ambient and coefficient radii. -/
theorem exactBoundaryCoordinates_of_cover
    (f : E → M) (Q : Submodule ℝ E) (S : Set M)
    {nativeRadius a η ρ r : ℝ}
    (ha : a ≤ nativeRadius) (hrη : r ≤ η) (hrρ : r ≤ ρ)
    (hInj : InjOn f (ball 0 nativeRadius))
    (hCover : ∀ y ∈ S, dist y (f 0) < η →
      ∃ v ∈ (Q : Set E) ∩ ball 0 a, f v = y)
    (hTrace : ∀ v ∈ ball (0 : E) ρ, f v ∈ S ↔ v ∈ Q) :
    ExactBoundaryCoordinates f Q S nativeRadius r := by
  refine ⟨fun v hv ↦ hTrace v (ball_subset_ball hrρ hv), ?_⟩
  intro y hy hNear
  obtain ⟨v, hv, hfv⟩ := hCover y hy (hNear.trans_le hrη)
  have hvNative : v ∈ ball (0 : E) nativeRadius := ball_subset_ball ha hv.2
  exact ⟨v, ⟨hv.1, hvNative⟩, hfv,
    fun w hw hfw ↦ hInj hw hvNative (hfw.trans hfv.symm)⟩

omit [IsManifold I ∞ M] in
/-- Uniform ambient inverse existence and the exact nonlinear trace iff
for the same spatial tube.  Invertibility of its differential and equal
brane dimensions are used, not a supplied reverse trace implication. -/
theorem exists_uniform_spatial_boundary_radii
    (B : BraneData I M) [B.model.Boundaryless]
    [IsManifold B.model ∞ B.carrier] [FiniteDimensional ℝ B.modelSpace]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (hLoc : IsUniformlyLocallyConnected B.support)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    ∃ η > (0 : ℝ), ∃ r > (0 : ℝ), r < R ∧
      ∀ (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
        (T : SpatialStripTube I (M := M) δ planes) (w : ℝ × ℝ),
        w ∈ Floer.closedStrip → R ≤ T.radius →
        ∀ Q : Submodule ℝ E,
          finrank ℝ Q = finrank ℝ B.modelSpace →
          (∀ v ∈ Q, v ∈ ball (0 : E) R → T.tube (w, v) ∈ B.support) →
          (∀ v ∈ ball (0 : E) R,
            dist (T.tube (w, v)) (T.tube (w, 0)) ≤ L * ‖v‖ ∧
            ‖v‖ ≤ L * dist (T.tube (w, v)) (T.tube (w, 0))) →
          (∀ y ∈ B.support, dist y (T.tube (w, 0)) < η →
            ∃ v ∈ (Q : Set E) ∩ ball 0 (R / 2), T.tube (w, v) = y) ∧
          (∀ v ∈ ball (0 : E) r, T.tube (w, v) ∈ B.support ↔ v ∈ Q) := by
  obtain ⟨η, hη, r, hr, hrR, hUse⟩ :=
    exists_uniform_fibre_trace_radii (E := E) B.support hLoc hR hL
  refine ⟨η, hη, r, hr, hrR, fun δ planes T w hw hRad Q hDim hForward hBound ↦ ?_⟩
  let f : E → M := fun v ↦ T.tube (w, v)
  have hFibre : ContDiff ℝ ∞ (fun v : E ↦ (w, v)) :=
    contDiff_const.prodMk contDiff_id
  have hSmooth : ContMDiffOn 𝓘(ℝ, E) I ∞ f (ball 0 T.radius) :=
    T.tube_smooth.comp hFibre.contMDiff.contMDiffOn
      (fun _ hv ↦ ⟨hw, hv⟩)
  have hHalf : ball (0 : E) (R / 2) ⊆ ball 0 T.radius :=
    ball_subset_ball ((half_lt_self hR).le.trans hRad)
  have hHalfR : ball (0 : E) (R / 2) ⊆ ball 0 R :=
    ball_subset_ball (half_lt_self hR).le
  have hClosed : closedBall (0 : E) (R / 2) ⊆ ball 0 T.radius :=
    closedBall_subset_ball ((half_lt_self hR).trans_le hRad)
  have hLocal (v : E) (hv : v ∈ (Q : Set E) ∩ ball 0 (R / 2)) :
      f '' ((Q : Set E) ∩ ball 0 (R / 2)) ∈ 𝓝[B.support] (f v) := by
    apply spatialFiberBoundary_image_mem_nhdsWithin B hB f Q (R / 2)
      (hSmooth.mono hHalf) (fun u hu ↦ hForward u hu.1 (hHalfR hu.2))
      hDim hv.1 hv.2
    intro u u' huu'
    apply (T.tube_frame w v (hHalf hv.2)).symm.injective
    rw [T.tube_frame_symm w v (hHalf hv.2) u,
      T.tube_frame_symm w v (hHalf hv.2) u']
    exact huu'
  exact hUse f Q (hSmooth.continuousOn.mono hClosed)
    (fun v hv ↦ (hBound v hv).2) hLocal
    (hForward 0 Q.zero_mem (mem_ball_self hR))
    ((T.tube_injective w).mono (ball_subset_ball hRad))
    (fun v hv ↦ (hBound v hv).1) hForward

end JainFirst.Unconditional.DiscFaceBoundaryTraces
