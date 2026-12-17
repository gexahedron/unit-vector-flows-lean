module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! Raise the neck threshold without changing the original parameters. -/

@[expose] public section

open Set

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

set_option autoImplicit false

/-- Literal inclusion of a later ray into the original retained ray. -/
def neckRayInclusion {start neck : ℝ} (h : start ≤ neck) (R : Ici neck) : Ici start :=
  ⟨R.val, h.trans R.property⟩

/-- Raising only the threshold is a continuous parameter restriction. -/
theorem continuous_neckRayInclusion {start neck : ℝ} (h : start ≤ neck) :
    Continuous (neckRayInclusion h) :=
  continuous_subtype_val.subtype_mk _

end JainFirst.Unconditional.ContinuationPhysicalPhase

