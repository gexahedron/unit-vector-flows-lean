module

public import JainFirst.Pairwise.NativeRestoredTrineGeometry
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Physical interior and both-edge regularity at the entire original tube radius. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredGluing

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient
open JainFirst.NativePairedCompletedZero
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance (side : Bool) :
    IsManifold (trineArcBrane side).model ∞ (trineArcBrane side).carrier :=
  trineArcBrane_isManifold side
local instance (side : Bool) : (trineArcBrane side).model.Boundaryless :=
  trineArcBrane_boundaryless side

theorem physical_weak_bootstrap
    {D : StripData trineProductForm} {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
    (principal : Point → Fibre → Fibre →L[ℝ] Fibre) (lower : Point → Fibre → Fibre)
    (hprincipal : ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ principal q.1 q.2)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) S.radius))
    (hlower : ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ lower q.1 q.2)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) S.radius))
    (hcoeff : ∀ w ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      principal w x = S.pairPrincipalInFrame D w x ∧ lower w x = S.pairZerothResidualInFrame D w x)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hWeak : IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
      (fun z x ↦ principal (z.re, z.im) x) (fun z x ↦ -lower (z.re, z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re, z.im)))
    (hsupport : ∀ side : Bool, ∀ s : ℝ,
      stripMap (S.map b) (s, if side then 1 else 0) ∈ range (boundaryEmbedding side)) :
    ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (S.map b)) Floer.closedStrip := by
  have hsmall : ‖S.fullBoundedValue b‖ < S.radius := by
    have h := hb
    rw [S.region_eq_fullBoundedValue_preimage, mem_preimage, mem_ball_zero_iff] at h
    exact h
  have hinterior := weak_smooth_interior
    (S := S) (principal := principal) (lower := lower)
    (r := S.radius) (hrS := le_rfl) (hcoeff := hcoeff) (b := b) (hb := hb)
    (hsmall := hsmall) (hWeak := hWeak) hprincipal hlower
  have hboundary (side : Bool) (s : ℝ) :
      ContMDiffWithinAt 𝓘(ℝ, Point) I₃ ∞ (stripMap (S.map b)) Floer.closedStrip
        (s, stripBoundaryTime side) := by
    exact weak_physical_smooth_at_boundary
      (IB := (trineArcBrane side).model) (N := (trineArcBrane side).carrier)
      (C := ambientGeometry D) (S := S) (principal := principal) (lower := lower)
      (r := S.radius) (hr := S.radius_pos) (hrS := le_rfl) (hcoeff := hcoeff)
      (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
      hσ (boundaryEmbedding side) (boundaryEmbedding_lagrangian side)
      (boundary_half_dimension side) side
      (by simpa only [stripBoundaryTime] using hsupport side) s
  intro w hw
  rcases w with ⟨s, t⟩
  change 0 ≤ t ∧ t ≤ 1 at hw
  rcases eq_or_lt_of_le hw.1 with h0 | h0
  · subst t
    simpa [stripBoundaryTime] using hboundary false s
  rcases eq_or_lt_of_le hw.2 with h1 | h1
  · subst t
    simpa [stripBoundaryTime] using hboundary true s
  have hi : (s, t) ∈ Floer.openStrip := ⟨h0, h1⟩
  exact ((hinterior.2 _ hi).contMDiffAt
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hi)).contMDiffWithinAt

end JainFirst.Pairwise.NativeRestoredGluing
