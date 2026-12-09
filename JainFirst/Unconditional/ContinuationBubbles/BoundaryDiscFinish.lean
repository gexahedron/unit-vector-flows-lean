module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc
public import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! The finite-area physical readback of the rescaled graph is the actual
disc bubble on the original frozen boundary. The terminal filling has the
same half-plane map and area, retains the infinity mark, and is not allowed
to choose a new map or a substitute boundary. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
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

/-- A nonconstant confined vertical graph half-plane with finite physical
area yields the original frozen disc. The nonconstancy may be checked in
the graph, since its constant source projection leaves exactly the same
nonconstant physical fibre. The mark 1 is the point at infinity. -/
theorem finite_area_boundary_bubble_of_frozen_graph
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) (hf : form.IsNondegenerate) (hClosed : form.IsClosed)
    (D : ContinuationData form) {e : M → Y} (he : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ e)
    {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) (hCJ : IsClosed (range j))
    {L : Set M} (hL : L = range j) {K : Set M} (hK : IsCompact K) {p : R2}
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ boundaryHalfPlane)
    (hSource : ∀ z ∈ boundaryHalfPlane, (G (Γ z)).1 = p)
    (hCR : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin Ic Ig Γ boundaryHalfPlane z Complex.I =
        SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
          (Γ z) (mfderivWithin Ic Ig Γ boundaryHalfPlane z (1 : ℂ)))
    (hTrace : ∀ z, z.im = 0 → (G (Γ z)).2 ∈ L)
    (hConf : MapsTo (fun z ↦ (G (Γ z)).2) boundaryHalfPlane K)
    (hArea : IntegrableOn (boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) boundaryHalfPlane)
      boundaryHalfPlane)
    (hNC : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, Γ x ≠ Γ y) :
    ∃ d : HolomorphicDisc I L (D.complexStructure.freezeSmooth p),
      d.val.Nonconstant ∧ 0 < d.val.area form ∧
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = (G (Γ z)).2) ∧
      d.val.area form =
        ∫ z in boundaryHalfPlane, boundaryAreaDensity form (fun q ↦ (G (Γ q)).2) boundaryHalfPlane z ∧
      d.val 1 ∈ L ∧ MapsTo d.val (closedBall 0 1) K := by
  subst L
  let v := fun z ↦ (G (Γ z)).2
  let J := D.complexStructure.freezeSmooth p
  have hTame : form.Tames J := continuation_frozen_tame D p
  obtain ⟨hv,hEq⟩ := frozen_physical_equation_of_graph G hf D
    ((uniqueDiffOn_setOfPred_le_im 0).uniqueMDiffOn) hΓ hSource hCR
  have hvNC : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hNC
    exact ⟨x,hx,y,hy,fun h ↦ hxy (G.injective (Prod.ext ((hSource x hx).trans (hSource y hy).symm) h))⟩
  obtain ⟨d,hRead,hEnergy,hn,hKD⟩ :=
    CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined
      he hK hCJ hf hClosed hTame hj hv hEq hTrace hArea hConf
  have hdNC := hn hvNC
  have hdPos := CrossBlock.holomorphicDisc_area_pos d hTame hdNC
  have hMark : d.val 1 ∈ range j := d.val.boundary (by simp [discBoundary])
  exact ⟨d,hdNC,hdPos,hRead,hEnergy,hMark,hKD⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.finite_area_boundary_bubble_of_frozen_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.finite_area_boundary_bubble_of_frozen_graph
