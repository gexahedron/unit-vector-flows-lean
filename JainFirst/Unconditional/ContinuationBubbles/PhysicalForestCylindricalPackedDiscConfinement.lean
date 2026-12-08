module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscRays

/-! Compact confinement of both literal packed boundary rays. The
parent point is finite; the child terminal value is the actual
compactified infinity mark and retains the same native label. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D' : ContinuationData form} {p : R2} {lo hi K : Set M}
  {v₀ v₁ : ℂ → M}

/-- The entire real ray functions used by the retained cylindrical
analytic theorem lie in the same original compact confinement set. -/
theorem native_cylindrical_packed_disc_real_rays_confined
    (T₀ : FrozenPayloadOnChart D' p lo hi K v₀ HP)
    (T₁ : FrozenPayloadOnChart D' p lo hi K v₁ HP)
    {z : ℂ} (hz : z.im = 0) :
    MapsTo (fun t : ℝ ↦ v₁ (z+(t:ℂ))) univ K ∧
    MapsTo (fun t : ℝ ↦ v₀ (t:ℂ)) univ K ∧
    v₁ z ∈ K ∧ T₀.payload.attachmentValue ∈ K := by
  obtain ⟨h₀,hy⟩ := T₀.original_root_ray_confined
  obtain ⟨h₁,_⟩ := T₁.original_root_ray_confined
  refine ⟨fun t _ ↦ h₁ ?_,fun t _ ↦ h₀ ?_,h₁ ?_,hy⟩
  · change 0 ≤ (z+(t:ℂ)).im
    simp [hz]
  · change 0 ≤ (t:ℂ).im
    simp
  · change 0 ≤ z.im
    simp [hz]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_packed_disc_real_rays_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_packed_disc_real_rays_confined
