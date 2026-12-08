module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentChart
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLabels
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame

/-! The actual continuation graph need only be tame in the open
neighborhood of its compact working image. Its boundary chart uses
the localized copy of exactly the actual original graph label. -/

@[expose] public noncomputable section

open Manifold Metric Module Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "n" => finrank ℝ F
local notation "V" => BoundaryCoordinates n

/-- Exact locally tame graph chart at a point of its actual boundary
label, including coercivity in the original scaled graph area. -/
theorem exists_open_neck_adapted_boundary_chart
    (hω : form.IsNondegenerate) (U : Opens M)
    (hT : ∀ x ∈ U, ∀ a ≠ 0, 0 < form.eval₂ x a (J x a))
    {j : N → M} (hj : hω.IsLagrangianEmbedding I' j) (p : U) (hp : (p : M) ∈ range j) :
    let Ω := (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val form : SmoothTwoForm I U)
    let JU := restrictGraphStructure J U
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ,V) U V ∞) (r : ℝ),
      p ∈ ψ.source ∧ ψ p = 0 ∧ 0 < r ∧ closedBall 0 r ⊆ ψ.target ∧
      ψ.toOpenPartialHomeomorph.IsImage ((Subtype.val : U → M) ⁻¹' range j) (boundaryPlane n) ∧
      (∀ z ∈ ψ.target ∩ (boundaryPlane n : Set V),
        JU.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n) ∧
      (∀ z ∈ closedBall (0 : V) r, ∀ v : V,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ stripEndSymplecticForm n v
          (JU.chartPushforward ψ.toOpenPartialHomeomorph z v)) ∧
      ∃ c > 0, ∀ z ∈ closedBall (0 : V) r, ∀ v : V,
        c * ‖v‖ ^ 2 ≤ boundaryChartForm Ω ψ z
          ![v,JU.chartPushforward ψ.toOpenPartialHomeomorph z v] := by
  let jU := openGraphLabel U hj.isImmersion.contMDiff.continuous
  have hRange : range jU = (Subtype.val : U → M) ⁻¹' range j := openGraphLabel_range ..
  have hpU : p ∈ range jU := hRange.symm ▸ hp
  obtain ⟨q,hq⟩ := hpU
  obtain ⟨ψ,r,hSource,hZero,hr,hK,hLabel,hStd,hNear,hArea⟩ :=
    exists_neck_adapted_boundary_chart (hω.mpullback_subtype_val U)
      (restrictGraphStructure_tame U hT) (openGraphLabel_isLagrangian U hω hj) q
  exact ⟨ψ,r,hq ▸ hSource,hq ▸ hZero,hr,hK,hRange ▸ hLabel,hStd,hNear,hArea⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_open_neck_adapted_boundary_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_open_neck_adapted_boundary_chart
