module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryGeometry
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes

/-! Literal source geometry of the comparable compact boundary chart.
Both physical edges and the sign of the comparable scale are retained. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- Literally the same source point on the unshifted original strip.
The horizontal displacement is counted once. -/
theorem compact_boundary_comparable_signed_source
    (top : Bool) (p : R2) (c : ℂ) (d s : ℝ) (z : ℂ) :
    L (aff ((s : ℂ) + LInv (boundarySourceAffine top p c)) (if top then -d else d) z) =
      boundarySourceAffine top p (aff c d z) + (s,0) := by
  rw [compact_boundary_comparable_signed_affine top p c d z,
    ← show L (s : ℂ) = (s,0) from by simp [Complex.equivRealProdCLM_apply], ← map_add]
  congr 1
  simp only [StableExtraction.planeRescale]
  abel

/-- Positive comparable dilations in the signed closed half-plane
provide a fence, a literal-edge shape, and the original physical root. -/
theorem compact_boundary_comparable_actual_geometry
    (top : Bool) (p : R2) (hp : p.2 = if top then 1 else 0)
    (s : ℕ → ℝ) {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    let C n := (s n : ℂ) + LInv (boundarySourceAffine top p (c n))
    let r n := if top then -d n else d n
    NativeAffineSourceFence C r HP ∧ Nonempty (NativePhysicalChartShape C r HP) ∧
      NativeAffineRootAnchor s C r p := by
  dsimp only
  let c' n := LInv (boundarySourceAffine top p (c n))
  have hEdge n : (c' n).im = if top then 1 else 0 := by
    calc
      (c' n).im = (boundarySourceAffine top p (c n)).2 := rfl
      _ = p.2 := boundarySourceAffine_trace top p (hcR n)
      _ = _ := hp
  have hc' : Tendsto c' atTop (𝓝 (LInv p)) := by
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp
      (((boundarySourceAffine_smooth top p).continuous.tendsto' _ _
        (boundarySourceAffine_zero top p)).comp hc)
  have hCenter : (fun n ↦ (s n : ℂ) + c' n) = fun n ↦
      compactRootPhysicalCenter (some top) (s n) (c' n) := by
    funext n
    apply congrArg ((s n : ℂ) + ·)
    cases top <;> apply Complex.ext <;>
      simp [compactRootLocalAnchor,descendantBoundaryAnchor,hEdge]
  rw [hCenter]
  have hScale : (fun n ↦ if top then -d n else d n) =
      fun n ↦ compactRootSignedScale (some top) (d n) := by
    cases top <;> rfl
  rw [hScale]
  exact ⟨native_boundary_chart_source_fence top hd,⟨native_fixed_signed_edge_shape top hd⟩,
    native_signed_root_anchor (some top) hc' hd₀ (fun b hb ↦ by
      cases Option.some.inj hb
      exact hp)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_signed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_signed_source

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_actual_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_actual_geometry
