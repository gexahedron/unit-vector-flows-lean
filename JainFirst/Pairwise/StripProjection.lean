module

public import JainFirst.Pairwise.NativePlanarBarrier
public import JainFirst.Floer.StripCore

/-! # The planar image barrier for a projected Floer strip -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer NativePlanarBarrier

/-- Boundary support and asymptotic chord conditions supply the four faces of
the compact square. Holomorphicity is required only over the exterior region. -/
theorem projectedStrip_avoids {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord D L₀ L₁} (u : Strip D x y) (proj : C(M, ℂ)) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hu : ¬ Bornology.IsBounded U)
    (h₀ : MapsTo proj L₀ Uᶜ) (h₁ : MapsTo proj L₁ Uᶜ)
    (hx : ∀ t, proj (x.val t) ∉ U) (hy : ∀ t, proj (y.val t) ∉ U)
    (hhol : DifferentiableOn ℂ (complexStripMap (proj.comp u.map))
      (Complex.im ⁻¹' Ioo 0 1 ∩ complexStripMap (proj.comp u.map) ⁻¹' U)) :
    ∀ z, proj (u.map z) ∉ U := by
  apply unbounded_region_avoided (proj.comp u.map) hc hu
  · intro t
    simpa only [ContinuousMap.comp_apply, u.atOutput] using hy t
  · intro t
    simpa only [ContinuousMap.comp_apply, u.atInput] using hx t
  · exact fun s ↦ h₀ (u.atLower s)
  · exact fun s ↦ h₁ (u.atUpper s)
  · intro z h₀z h₁z hz
    exact hhol.analyticAt (((isOpen_Ioo.preimage Complex.continuous_im).inter
      (ho.preimage (continuous_complexStripMap _))).mem_nhds ⟨⟨h₀z, h₁z⟩, hz⟩)

end JainFirst.Pairwise
