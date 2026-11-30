module

public import JainFirst.NativeInterface.V2.Milestones
public import JainFirst.Floer.SplitProductRigidStrips
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.NativeInterface.V2.Rigid

/-! The native unary quotient correspondence restricts to the actual isolated
points, preserving their geometric class and energy readouts. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (a b : O) (input output : D.Generators a b)

local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input

private theorem isOpen_singleton_iff_of_homeomorph {α β : Type}
    [TopologicalSpace α] [TopologicalSpace β] (e : α ≃ₜ β) (q : α) :
    IsOpen ({q} : Set α) ↔ IsOpen ({e q} : Set β) := by
  have he : e ⁻¹' ({e q} : Set β) = ({q} : Set α) := by
    ext z
    simpa only [mem_preimage, mem_singleton_iff] using
      (e.injective.eq_iff : e z = e q ↔ z = q)
  rw [← he]
  exact e.isOpen_preimage

/-- The isolated points used by the geometric unary count correspond exactly
to the isolated points used by the strip count. -/
def unaryRigidEquivalenceOfHomeomorph (e : D.Moduli X x output ≃ₜ StripModuli input output) :
    D.Rigid X x output ≃ SplitProduct.IsolatedStrip input output :=
  e.toEquiv.subtypeEquiv (isOpen_singleton_iff_of_homeomorph e)

/-- The lifted rigid bijection reads back the same normalized class on each
actual original configuration representative. -/
theorem exists_unaryRigidEquivalence_of_realization (h : UnaryStripRealization D a b) :
    ∃ e : D.Rigid X x output ≃ SplitProduct.IsolatedStrip input output,
      ∀ (q : D.Rigid X x output) (u : D.Configurations X x output),
        rigidPoint D X x output q = moduliPoint D X x output u →
        ∃ v : {v : Strip input output // v.Nonstationary},
          (e q).val = stripPoint (D.pairData a b) input output v ∧
          D.configurationClass X x output u = stripClassWithLabels D a b v.val ∧
          u.val.2.solution.energy = v.val.energy := by
  obtain ⟨e,hE⟩ := h input output
  refine ⟨unaryRigidEquivalenceOfHomeomorph D a b input output e,fun q u hq ↦ ?_⟩
  obtain ⟨v,hv,hEnergy,hClass,_⟩ := hE u
  exact ⟨v,(congrArg e hq).trans hv,hClass,hEnergy⟩

end JainFirst.NativeInterface.V2
