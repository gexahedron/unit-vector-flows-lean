module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryDiscFinish
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! At a frozen physical graph of a fixed pair, graph boundary labels
are the actual product of the source line and the fixed brane. The
physical disc retains the native structure, area and half-plane map. -/

@[expose] public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

variable {E H M F H' N Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Exact terminal disc for a fixed-pair physical graph, applicable to the
compact continuation comparison and to each original autonomous end.
The boundary can be either original edge; its actual label is the given
native brane. -/
theorem fixed_boundary_disc_of_physical_graph
    (hf : form.IsNondegenerate) (hClosed : form.IsClosed)
    (D : ContinuationData form) {e : M → Y} (he : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ e)
    {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) (hCJ : IsClosed (range j))
    {L : Set M} (hL : L = range j) {K : Set M} (hK : IsCompact K) {p : R2}
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ boundaryHalfPlane)
    (hSource : ∀ z ∈ boundaryHalfPlane, (Γ z).1 = p)
    (hCR : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin Ic Ig Γ boundaryHalfPlane z Complex.I =
        continuationPhysicalGraphACS hf D (Γ z) (mfderivWithin Ic Ig Γ boundaryHalfPlane z (1 : ℂ)))
    (hTrace : ∀ z, z.im = 0 → Γ z ∈ range (Prod.map (graphBoundaryLine p.2) j))
    (hConf : MapsTo (Prod.snd ∘ Γ) boundaryHalfPlane K)
    (hArea : IntegrableOn (boundaryAreaDensity form (Prod.snd ∘ Γ) boundaryHalfPlane) boundaryHalfPlane)
    (hNC : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, Γ x ≠ Γ y) :
    ∃ d : HolomorphicDisc I L (D.complexStructure.freezeSmooth p),
      d.val.Nonconstant ∧ 0 < d.val.area form ∧
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = (Γ z).2) ∧
      d.val.area form = ∫ z in boundaryHalfPlane, boundaryAreaDensity form (Prod.snd ∘ Γ) boundaryHalfPlane z ∧
      d.val 1 ∈ L ∧ MapsTo d.val (closedBall 0 1) K := by
  let G := Diffeomorph.refl Ig (R2 × M) ∞
  have hCR' : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin Ic Ig Γ boundaryHalfPlane z Complex.I =
        SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
          (Γ z) (mfderivWithin Ic Ig Γ boundaryHalfPlane z (1 : ℂ)) := by
    simpa only [G,SmoothAlmostComplexStructure.pullback_refl] using hCR
  have hTr (z : ℂ) (hz : z.im = 0) : (G (Γ z)).2 ∈ L := by
    have h := hTrace z hz
    rw [graphProductLabel_range] at h
    exact hL.symm ▸ h.2
  exact finite_area_boundary_bubble_of_frozen_graph G hf hClosed D he hj hCJ hL hK hΓ
    hSource hCR' hTr hConf hArea hNC

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.fixed_boundary_disc_of_physical_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.fixed_boundary_disc_of_physical_graph
