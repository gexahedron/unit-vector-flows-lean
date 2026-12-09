module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.PaperFaithful.FinalHarmonicAtlas
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyCoherentData

/-!
# Coherence and product boundary of the selected geometry (package G2-A1)

For every seed parameter `a`, the selected geometry `D⋆ a = selectedGeometry G φ a` is
realized-coherent on the harmonic centered atlas with the product structure `J₀` on every
label (`blockSeedParameterGeometry_realizedCoherent`, whose only inputs are the round pair
ends `selectedPair_ends`). Reading off that witness gives the specification fields
`coherence` (`V4.PerturbationCoherence`) and `productBoundary` (the four
`V4.BoundaryStructureAt _ _ J₀` clauses).

Also: `selectedPair_freezeSmooth_ends`, the frozen form of the round ends (`hBoundary` of
`Chart/NativeChartSelected.lean`, `exists_selectedNativeChartData`).
-/

public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **The chart agent's `hBoundary`**: every selected pair structure, frozen at `t = 0` or `t = 1`,
is the smooth product structure `J₀`. -/
theorem selectedPair_freezeSmooth_ends (a b : Option V2.Label) (t : ℝ) (ht : t = 0 ∨ t = 1) :
    (selectedPair G φ a b).complexStructure.freezeSmooth t = potentialProductStructure (Dart E) := by
  apply SmoothAlmostComplexStructure.toEndomorphism_injective
  apply ContMDiffSection.ext
  intro x
  have hfreeze : ((selectedPair G φ a b).complexStructure.freezeSmooth t).toEndomorphism x =
      (selectedPair G φ a b).complexStructure.tangentEndomorphism (t, x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact (selectedPair G φ a b).complexStructure.freeze_apply t x v
  rw [hfreeze]
  rcases ht with rfl | rfl
  · exact (selectedPair_ends G φ a b x).1
  · exact (selectedPair_ends G φ a b x).2

/-- The realized coherent witness of `D⋆ a` on the harmonic centered atlas. -/
theorem selectedGeometry_realizedCoherent (a : V5.Native.HamiltonianSeedParameters) :
    NativeInterface.V2.Coherent (selectedGeometry G φ a)
      (affineNormalizedCenteredAtlas (Option V2.Label))
      (affineNormalizedCenteredCornerTransition (Option V2.Label))
      (fun _ ↦ potentialProductStructure (Dart E)) := by
  rw [selectedGeometry_eq]
  exact blockSeedParameterGeometry_realizedCoherent (selectedPair G φ)
    (potentialProductStructure (Dart E))
    (Native.Slice.Block.productStructure_compatible (Dart E)) (selectedDegree G φ)
    (fun X Y x ↦ (selectedPair_ends G φ X Y x).1) (fun X Y x ↦ (selectedPair_ends G φ X Y x).2)
    (selectedSeed E) (selectedSeed_smooth E) a

/-- The native coherence of `D⋆ a` for the fixed harmonic atlas. -/
theorem selectedGeometry_nativeCoherent (a : V5.Native.HamiltonianSeedParameters) :
    NativeInterface.Coherent (selectedGeometry G φ a)
      (affineNormalizedCenteredAtlas (Option V2.Label))
      (fun _ ↦ potentialProductStructure (Dart E)) :=
  (selectedGeometry_realizedCoherent G φ a).2.2.2.1

/-- **Spec field `coherence`** (P4, P5, P7) for every seed parameter. -/
theorem selectedGeometry_perturbationCoherence (a : V5.Native.HamiltonianSeedParameters) :
    V4.PerturbationCoherence (selectedGeometry G φ a) :=
  PaperFaithful.perturbationCoherence_of_harmonicCoefficients
    (selectedGeometry_nativeCoherent G φ a)

/-- **Spec field `productBoundary`** (P3, N06), all four labels, every seed parameter. -/
theorem selectedGeometry_boundaryStructureAt (a : V5.Native.HamiltonianSeedParameters)
    (lab : Option V2.Label) :
    V4.BoundaryStructureAt (selectedGeometry G φ a) lab (potentialProductStructure (Dart E)) :=
  PaperFaithful.boundaryStructureAt_of_harmonicCoefficients
    (selectedGeometry_nativeCoherent G φ a) lab

end JainFirst.Unconditional.Polygon
