module

public import JainFirst.Floer.GraphConstantDiscCoordinates
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import all TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The original brane chart of a constant disc

An adapted ambient chart identifies the actual boundary support with its
horizontal plane. Restricting that same chart gives an open chart from
the retained tangent plane to the original support subtype. Its physical
value is exactly the map used by the constant-disc nonlinear section.
-/

public noncomputable section

open Function Set TauCeti
open scoped Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]

/-- Read the horizontal coordinate into the actual retained tangent
plane, using precisely the ambient adapted linear equivalence. -/
def graphConstantDiscHorizontalRead (P : Submodule ℝ E) (L : E ≃L[ℝ] F × F)
    (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P) : (F × F) →L[ℝ] P :=
  (L.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ F F).prod (0 : (F × F) →L[ℝ] F))).codRestrict P (by
      intro v
      apply (hP _).1
      change (L (L.symm (v.1, 0))).2 = 0
      rw [L.apply_symm_apply])

/-- On the original tangent plane, the horizontal reader is inverse to
the very same adapted linear map. -/
theorem graphConstantDiscHorizontalRead_leftInverse (P : Submodule ℝ E)
    (L : E ≃L[ℝ] F × F) (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P) (v : P) :
    graphConstantDiscHorizontalRead P L hP (L v.val) = v := by
  apply Subtype.ext
  change L.symm ((L v.val).1, 0) = v.val
  have hv := (hP v.val).2 v.property
  rw [← hv, Prod.mk.eta, L.symm_apply_apply]

/-- The original ambient chart restricted to the actual support, with
values in the same tangent plane used by the completed source. -/
def graphConstantDiscSupportCoordinates (P : Submodule ℝ E)
    (ψ : OpenPartialHomeomorph M (F × F)) (S : Set M) (y : M)
    (hy : y ∈ ψ.source) (hS : y ∈ S)
    (hflat : ψ.IsImage S {v | v.2 = 0})
    (L : E ≃L[ℝ] F × F) (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P) :
    OpenPartialHomeomorph S P := by
  let R := graphConstantDiscHorizontalRead P L hP
  let ι : P → F × F := fun c ↦ ψ y + L c.val
  let π : F × F → P := fun v ↦ R (v - ψ y)
  have hy0 : (ψ y).2 = 0 := (hflat.apply_mem_iff hy).2 hS
  refine ψ.subtypeCoord S ⟨⟨y, hS⟩⟩ ι π ?_ ?_ ?_
    (continuous_const.add (L.continuous.comp continuous_subtype_val))
    (R.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  · intro c hc
    apply (hflat.symm_apply_mem_iff hc).2
    change (ψ y).2 + (L c.val).2 = 0
    rw [hy0, (hP c.val).2 c.property, add_zero]
  · intro x hx hxS
    have hx0 : (ψ x).2 = 0 := (hflat.apply_mem_iff hx).2 hxS
    change ψ y + L (R (ψ x - ψ y)).val = ψ x
    change ψ y + L (L.symm ((ψ x - ψ y).1, 0)) = ψ x
    rw [L.apply_symm_apply]
    apply Prod.ext
    · change (ψ y).1 + ((ψ x).1 - (ψ y).1) = (ψ x).1
      abel
    · change (ψ y).2 + 0 = (ψ x).2
      rw [hy0, hx0, add_zero]
  · intro c _
    change R (ψ y + L c.val - ψ y) = c
    rw [add_sub_cancel_left]
    exact graphConstantDiscHorizontalRead_leftInverse P L hP c

/-- The physical constant-disc brane chart, in the direction required
to attach the completed nonlinear zero chart to the original support. -/
def graphConstantDiscSupportChart (P : Submodule ℝ E)
    (ψ : OpenPartialHomeomorph M (F × F)) (S : Set M) (y : M)
    (hy : y ∈ ψ.source) (hS : y ∈ S)
    (hflat : ψ.IsImage S {v | v.2 = 0})
    (L : E ≃L[ℝ] F × F) (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P) :
    OpenPartialHomeomorph P S :=
  (graphConstantDiscSupportCoordinates P ψ S y hy hS hflat L hP).symm

variable (P : Submodule ℝ E) (ψ : OpenPartialHomeomorph M (F × F))
  (S : Set M) (y : M) (hy : y ∈ ψ.source) (hS : y ∈ S)
  (hflat : ψ.IsImage S {v | v.2 = 0})
  (L : E ≃L[ℝ] F × F) (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P)

private theorem supportChart_source_aux :
    (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP).source =
      {c : P | ψ y + L c.val ∈ ψ.target} := rfl

private theorem supportChart_target_aux :
    (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP).target =
      {x : S | x.val ∈ ψ.source} := rfl

/-- The chart's domain is exactly where the original physical formula
lies in the original ambient chart. -/
theorem graphConstantDiscSupportChart_source :
    (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP).source =
      {c : P | ψ y + L c.val ∈ ψ.target} :=
  supportChart_source_aux P ψ S y hy hS hflat L hP

/-- The target contains exactly the original support points seen by
the same ambient chart. -/
theorem graphConstantDiscSupportChart_target :
    (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP).target =
      {x : S | x.val ∈ ψ.source} :=
  supportChart_target_aux P ψ S y hy hS hflat L hP

private theorem supportChart_apply_aux (c : P)
    (hc : ψ y + L c.val ∈ ψ.target) :
    (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP c).val =
      ψ.symm (ψ y + L c.val) := by
  classical
  change (if h : ψ y + L c.val ∈ ψ.target then
      (⟨ψ.symm (ψ y + L c.val), (hflat.symm_apply_mem_iff h).2 (by
        change (ψ y).2 + (L c.val).2 = 0
        rw [(hflat.apply_mem_iff hy).2 hS, (hP c.val).2 c.property, add_zero])⟩ : S)
    else Classical.choice ⟨⟨y, hS⟩⟩).val = ψ.symm (ψ y + L c.val)
  rw [dite_eq_left hc]

/-- On its exact source, the chart is the literal constant physical
map from the nonlinear section. -/
theorem graphConstantDiscSupportChart_apply (c : P)
    (hc : ψ y + L c.val ∈ ψ.target) :
    (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP c).val =
      ψ.symm (ψ y + L c.val) :=
  supportChart_apply_aux P ψ S y hy hS hflat L hP c hc

/-- The zero tangent vector is in the original support chart. -/
theorem graphConstantDiscSupportChart_zero_mem :
    (0 : P) ∈ (graphConstantDiscSupportChart P ψ S y hy hS hflat L hP).source := by
  rw [graphConstantDiscSupportChart_source]
  simpa only [mem_ofPred_eq, Submodule.coe_zero, map_zero, add_zero] using ψ.map_source hy

/-- The centre of this chart is exactly the retained physical point. -/
theorem graphConstantDiscSupportChart_zero :
    graphConstantDiscSupportChart P ψ S y hy hS hflat L hP 0 = ⟨y, hS⟩ := by
  apply Subtype.ext
  rw [graphConstantDiscSupportChart_apply P ψ S y hy hS hflat L hP 0
    (by simpa only [Submodule.coe_zero, map_zero, add_zero] using ψ.map_source hy)]
  simpa only [Submodule.coe_zero, map_zero, add_zero] using ψ.left_inv hy

end JainFirst.NativeInterface.V2
