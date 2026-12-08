module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback

/-! Filling finitely many defects does not replace the native chart
or alter actual raw convergence off those same points. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {c : ℕ → ℂ}
  {r : ℕ → ℝ} {v w : ℂ → M} {S : Set ℂ} {Z : Finset ℂ}

/-- Inserting the analytically filled limit at the exceptional points
does not change this chart's actual smooth convergence certificate on
its good windows. This is equality off Z, not equality of energies. -/
theorem NativePhysicalAffineMapReadback.congr_limit
    (h : NativePhysicalAffineMapReadback u σ c r v S Z) (hEq : EqOn v w (S \ (Z : Set ℂ))) :
    NativePhysicalAffineMapReadback u σ c r w S Z := by
  refine ⟨h.smooth.congr hEq.symm,h.values.congr_right hEq,?_⟩
  intro q k
  have hDom : (S \ (Z : Set ℂ)) ∩ w ⁻¹' (extChartAt I q).source =
      (S \ (Z : Set ℂ)) ∩ v ⁻¹' (extChartAt I q).source := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,by simpa only [Set.mem_preimage,hEq hz.1] using hz.2⟩
    · intro hz
      exact ⟨hz.1,by simpa only [Set.mem_preimage,← hEq hz.1] using hz.2⟩
  rw [hDom]
  refine (h.jets q k).congr_right ?_
  intro z hz
  have hLocal : v =ᶠ[𝓝[S] z] w :=
    eventuallyEq_of_mem (inter_mem_nhdsWithin S
      (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.1.2)) hEq
  exact ((hLocal.fun_comp (extChartAt I q)).iteratedFDerivWithin_eq
    (congrArg (extChartAt I q) (hEq hz.1)) k)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalAffineMapReadback.congr_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalAffineMapReadback.congr_limit
