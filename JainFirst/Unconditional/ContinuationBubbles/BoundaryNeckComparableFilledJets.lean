module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFill
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableJets

/-! A comparable half-plane can be smooth at already collapsed points
without demanding convergence there. The unchanged trimmed chart
tests read the filled limiting graph through the original derivatives. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

local notation "HP" => boundaryHalfPlane

/-- Filling finitely many old defects preserves the all-orders within
jet convergence on compact chart tests away from those defects. -/
theorem tendsto_boundary_comparable_filled_jets
    {Z : Set ℂ} (hZ : Z.Finite) {v w : ℂ → M} (hFill : EqOn w v (HP \ Z))
    {u : ℕ → ℂ → M}
    (hJets : ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) HP) atTop
      ((HP \ Z) ∩ v ⁻¹' (extChartAt I p).source)) :
    ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ w) HP) atTop
      ((HP \ Z) ∩ w ⁻¹' (extChartAt I p).source) := by
  intro p k
  have hDom : (HP \ Z) ∩ w ⁻¹' (extChartAt I p).source =
      (HP \ Z) ∩ v ⁻¹' (extChartAt I p).source := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1,?_⟩
      change v z ∈ (extChartAt I p).source
      rw [← hFill hz.1]
      exact hz.2
    · intro hz
      refine ⟨hz.1,?_⟩
      change w z ∈ (extChartAt I p).source
      rw [hFill hz.1]
      exact hz.2
  rw [hDom]
  refine (hJets p k).congr_right ?_
  intro z hz
  have hEvent : w =ᶠ[𝓝[HP] z] v :=
    eventuallyEq_of_mem (inter_mem_nhdsWithin HP (hZ.isClosed.isOpen_compl.mem_nhds hz.1.2)) hFill
  exact ((hEvent.fun_comp (extChartAt I p)).iteratedFDerivWithin_eq
    (congrArg (extChartAt I p) (hFill hz.1)) k).symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.tendsto_boundary_comparable_filled_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.tendsto_boundary_comparable_filled_jets
