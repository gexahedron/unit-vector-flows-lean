module

public import JainFirst.Unconditional.CrossBlock.Compactness.BubbleGaps
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph

/-! Every descendant over one attaching point uses the very same frozen
native equation. Confined plane and boundary gaps therefore give one
strictly positive charge at that root, without compactness of the whole
cylindrical target. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M V B H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ B H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

local notation "Ic" => 𝓘(ℝ, ℂ)

/-- The exact frozen continuation structure on a confined physical plane has
a positive area gap. It is not necessary to move this curve to an autonomous
datum or replace its almost-complex structure. -/
theorem exists_continuation_frozen_plane_area_gap
    (D : ContinuationData form) (p : ℝ × ℝ)
    {e : M → V} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    let J := D.complexStructure.freezeSmooth p
    ∃ ε > 0, ∀ ⦃u : ℂ → M⦄, ContMDiff Ic I 3 u →
      (∀ z, mfderiv Ic I u z Complex.I = J (u z) (mfderiv Ic I u z (1 : ℂ))) →
      Integrable (boundaryAreaDensity form u univ) →
      (∀ z, u z ∈ K) → (¬ ∃ x, EqOn u (fun _ ↦ x) univ) →
      ε ≤ ∫ z, boundaryAreaDensity form u univ z := by
  dsimp only
  let J := D.complexStructure.freezeSmooth p
  let Js : OnePoint ℕ → SmoothAlmostComplexStructure I M := fun _ ↦ J
  have ht : ∀ q, form.Tames (Js q) := fun _ ↦ continuation_frozen_tame D p
  have hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun q ↦ (Js q).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z := by
    intro x z hz
    rw [tendstoContDiffAt_iff]
    intro k _
    have hJz := ((J.contDiffOn_inChart x) z hz).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)
    have hc : ContinuousAt (iteratedFDeriv ℝ k (J.inChart x)) z :=
      hJz.continuousAt_iteratedFDeriv (by simp)
    change Tendsto ((iteratedFDeriv ℝ k (J.inChart x)) ∘ Prod.snd) _ _
    exact hc.tendsto.comp tendsto_snd
  obtain ⟨ε,hε,hg⟩ := CrossBlock.Confined.exists_eventually_pos_plane_area_gap_confined
    ht hconv he heS hK
  exact ⟨ε,hε,mem_of_mem_nhds hg⟩

/-- On a retained fixed or frozen moving label, the true half-plane gap
charges a positive amount at the same compact root as its sphere bubbles. -/
theorem exists_continuation_frozen_halfPlane_area_gap (D : ContinuationData form)
    (p : ℝ × ℝ) (hω : form.IsNondegenerate)
    {e : M → V} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,V) ∞ e)
    {j : N → M} (hj : hω.IsLagrangianEmbedding I' j) (hclosed : IsClosed (range j))
    {K : Set M} (hK : IsCompact K) :
    let J := D.complexStructure.freezeSmooth p
    ∃ ε > 0, ∀ ⦃u : ℂ → M⦄, ContMDiffOn Ic I 3 u boundaryHalfPlane →
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin Ic I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin Ic I u boundaryHalfPlane z (1 : ℂ))) →
      (∀ z, z.im = 0 → u z ∈ range j) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane →
      MapsTo u boundaryHalfPlane K →
      (¬ ∃ x, EqOn u (fun _ ↦ x) boundaryHalfPlane) →
      ε ≤ ∫ z in boundaryHalfPlane, boundaryAreaDensity form u boundaryHalfPlane z :=
  CrossBlock.Confined.exists_pos_halfPlane_area_gap_confined
    (continuation_frozen_tame D p) hj hclosed he heS hK

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_continuation_frozen_plane_area_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_continuation_frozen_plane_area_gap

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_continuation_frozen_halfPlane_area_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_continuation_frozen_halfPlane_area_gap
