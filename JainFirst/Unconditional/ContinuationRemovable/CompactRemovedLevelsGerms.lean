module

public import JainFirst.Unconditional.ContinuationRemovable.CompactLimitInputWindow
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryFixed
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome

/-! Exact fixed-boundary germs on either original edge of the native
punctured strip, with the literal trace and retained compact target. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {form : SmoothTwoForm I M}

variable {B H' N : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ B H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Actual boundary removal on exactly the original, fixed trace, with
the original Hamiltonian retained and no assumed value at the puncture. -/
theorem native_fixed_boundary_puncture_germ
    (hω : form.IsSymplectic) {D : ContinuationData form}
    {ι : M → Y} (hι : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ ι)
    {j : N → M} (hj : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hjC : IsClosed (range j))
    {lo hi K : Set M} {Z : Finset R2} {v : R2 → M}
    (hInput : NativePunctureRemovalInput D (fun _ ↦ lo) (fun _ ↦ hi) K Z v)
    (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hjR : range j = if upper then hi else lo) :
    NativePunctureRemovalGerm D (fun _ ↦ lo) (fun _ ↦ hi) K v p := by
  classical
  obtain ⟨r,hW⟩ := hInput.exists_fixed_boundary_window upper hp
  have hTrace (q : R2) (hq : q ∈ ball p r \ {p}) (hqp : q.2 = p.2) : v q ∈ range j := by
    rw [hjR]
    exact hW.true_trace_off q hq hqp
  obtain ⟨x,hx,hxK,s,hs,hSmooth⟩ :=
    fixed_boundary_remove_native_puncture hω.isNondegenerate hω.isClosed D hι hj hjC
      hInput.target_compact upper hp hW.radius_pos hW.radius_le_one
      hW.smooth_off hW.equation_inside hW.energy_inside hW.confined_off hTrace
  have hAt : Function.update v p x p ∈ if upper then hi else lo := by
    simpa only [Function.update_self,← hjR] using hx
  refine ⟨ball p s,Function.update v p x,isOpen_ball,mem_ball_self hs.1,hSmooth,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact Function.update_of_ne (fun hh ↦ hq.2 (mem_singleton_iff.2 hh)) _ _
  · intro h
    cases upper with
    | false =>
      change p.2 = 0 at hp
      exact (h.1.ne' hp).elim
    | true =>
      change p.2 = 1 at hp
      exact (h.2.ne hp).elim
  · intro h
    cases upper with
    | false => exact hAt
    | true =>
      change p.2 = 1 at hp
      exact (zero_ne_one (h.symm.trans hp)).elim
  · intro h
    cases upper with
    | false =>
      change p.2 = 0 at hp
      exact (zero_ne_one (hp.symm.trans h)).elim
    | true => exact hAt
  · simpa only [Function.update_self] using hxK

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.native_fixed_boundary_puncture_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.native_fixed_boundary_puncture_germ
