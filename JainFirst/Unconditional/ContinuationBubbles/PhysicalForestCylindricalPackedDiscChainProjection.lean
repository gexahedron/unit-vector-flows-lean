module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscFences

/-! Exact zero drift and literal test-footprint readback for an old
packed disc on a true signed cylindrical edge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

theorem packed_disc_native_comparable_zero_drift
    {c : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ}
    (shape : NativePhysicalChartShape c r S) (top : Bool) (hEdge : shape.edge = some top)
    (q : R2) (hq : q.2 = if top then 1 else 0) (s d : ℕ → ℝ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    Tendsto (fun n ↦
      (cylindricalComparableCentre top (s ∘ τ) (fun n ↦ c (τ n)-(s (τ n):ℂ)) n-
        ((s (τ n):ℂ)+(c (τ n)-(s (τ n):ℂ))))/(d n:ℂ)) atTop (𝓝 0) := by
  have hCentre : ∀ᶠ n in atTop, originalMovingRootProjectedCentre top q s c n = c n :=
    native_original_root_boundary_center_eq s shape hEdge hq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hτ.tendsto_atTop.eventually hCentre] with n hn
  have hp : cylindricalComparableCentre top (s ∘ τ) (fun n ↦ c (τ n)-(s (τ n):ℂ)) n = c (τ n) :=
    (original_moving_root_projected_centre_eq_comparable top q hq (s ∘ τ) (c ∘ τ) n).symm.trans hn
  rw [hp,add_comm (s (τ n):ℂ),sub_add_cancel,sub_self,zero_div]

theorem packed_disc_native_comparable_signed_test
    (top : Bool) (q : R2) (hq : q.2 = if top then 1 else 0)
    (c : ℕ → ℂ) (s d : ℕ → ℝ) (τ : ℕ → ℕ) (T : Set ℂ) (n : ℕ) :
    originalNeckProbeFootprint (boundarySourceAffine top q) (s (τ n))
      (planeRescale (compactSignedNeckCenter top q (c (τ n)-(s (τ n):ℂ))) (d n) '' T) =
    physicalBubbleFootprint (cylindricalComparableCentre top (s ∘ τ)
      (fun n ↦ c (τ n)-(s (τ n):ℂ)) n) (cylindricalComparableScale top d n) T := by
  calc
    _ = physicalBubbleFootprint (originalMovingRootProjectedCentre top q (s ∘ τ) (c ∘ τ) n)
        (if top then -d n else d n) T :=
      original_moving_root_signed_lens_footprint_eq top q (s ∘ τ) (c ∘ τ) n (d n) T
    _ = _ := congrArg (fun z ↦ physicalBubbleFootprint z (if top then -d n else d n) T)
      (original_moving_root_projected_centre_eq_comparable top q hq (s ∘ τ) (c ∘ τ) n)

theorem packed_disc_native_signed_point_off_reflected_finite
    (top : Bool) (F : Finset ℂ) :
    ∀ site ∈ HP \ (F : Set ℂ),
      ((if top then -(1:ℝ) else 1):ℂ)*site ∉ F.map (compactBoundaryPhysicalOffsetEmbedding top) := by
  intro w hw hmem
  obtain ⟨z,hz,hzEq⟩ := Finset.mem_map.1 hmem
  change compactBoundaryPhysicalOffset top z = ((if top then -(1:ℝ) else 1):ℂ)*w at hzEq
  have he : ((if top then -(1:ℝ) else 1):ℂ)*w = compactBoundaryPhysicalOffset top w := by
    cases top <;> simp [compactBoundaryPhysicalOffset]
  rw [he] at hzEq
  exact hw.2 ((compact_boundary_physical_offset_injective top hzEq) ▸ hz)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_disc_native_comparable_zero_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_disc_native_comparable_zero_drift

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_disc_native_comparable_signed_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_disc_native_comparable_signed_test

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_disc_native_signed_point_off_reflected_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_disc_native_signed_point_off_reflected_finite
