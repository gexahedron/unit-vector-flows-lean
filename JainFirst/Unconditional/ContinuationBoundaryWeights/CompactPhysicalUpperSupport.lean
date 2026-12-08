module

public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian

/-! The actual analytic upper brane of a compact continuation endpoint
is the canonical upper label of the installed trace evaluation. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBoundaryWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section CompactPhysical

variable {E : Type} [Fintype E] [DecidableEq E]
  {R : ℝ} (hR : 0 < R) (hSmall : R < 1 / 8) (edge : E) (i : Finset E × Bool)

local notation "Analytic" => (JainFirst.Pairwise.nativeTraceEndStageBrane hR hSmall edge i).support
local notation "Label" => nativeTraceEndUpperSupport hR hSmall edge i

/-- The original analytic upper brane support is exactly its upper label
in the existing native trace-end coefficient family. -/
theorem compactPhysicalUpperSupport_eq :
    Analytic = Label :=
  (JainFirst.Pairwise.nativeTraceEndStageBrane_support hR hSmall edge i).trans
    (nativeTraceEndUpperSupport_eq_range hR hSmall edge i).symm

end CompactPhysical

end JainFirst.Unconditional.ContinuationBoundaryWeights

/-- info: 'JainFirst.Unconditional.ContinuationBoundaryWeights.compactPhysicalUpperSupport_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBoundaryWeights.compactPhysicalUpperSupport_eq
