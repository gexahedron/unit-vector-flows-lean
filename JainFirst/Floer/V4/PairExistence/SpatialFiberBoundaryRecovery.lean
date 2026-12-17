module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen

/-!
# Recovering the brane plane on a connected boundary neighbourhood

The inverse takes values in the closed plane on a clopen subset of the
connected neighbourhood. Relative openness comes from the restricted
fibre inverse and equality comes from full-fibre injectivity.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]

/-- The same full-fibre inverse lies in the trace plane on a connected
brane neighbourhood if it lies in that plane at one point. -/
theorem spatialFiberBoundary_recovery_mem_of_isConnected
    (Q : Submodule ℝ E) (r : ℝ) (f : E → M) (read : M → E)
    {S C : Set M} {p y : M} (hC : IsConnected C) (hCS : C ⊆ S)
    (hp : p ∈ C) (hy : y ∈ C)
    (hRead : ContinuousOn read C) (hBall : MapsTo read C (ball 0 r))
    (hRecover : ∀ z ∈ C, f (read z) = z) (hPlane : read p ∈ Q)
    (hInj : InjOn f (ball 0 r))
    (hLocal : ∀ x ∈ (Q : Set E) ∩ ball 0 r, f '' ((Q : Set E) ∩ ball 0 r) ∈ 𝓝[S] (f x)) :
    read y ∈ Q := by
  let A : Set C := {z | read z.val ∈ Q}
  have hClosed : IsClosed A := (Q.isClosed_of_finiteDimensional).preimage hRead.domRestrict
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h := hLocal (read z.val) ⟨hz, hBall z.property⟩
    rw [hRecover z.val z.property] at h
    have hzS : Tendsto (Subtype.val : C → M) (𝓝 z) (𝓝[S] z.val) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun w : C ↦ hCS w.property⟩
    filter_upwards [hzS.eventually_mem h] with w hw
    obtain ⟨x, hx, hxf⟩ := hw
    have he : x = read w.val := hInj hx.2 (hBall w.property) (hxf.trans (hRecover w.val w.property).symm)
    change read w.val ∈ Q
    rw [← he]
    exact hx.1
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  have hAll : A = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨⟨p, hp⟩, hPlane⟩
  exact show (⟨y, hy⟩ : C) ∈ A from hAll.symm ▸ mem_univ _

end JainFirst.Floer.V4
