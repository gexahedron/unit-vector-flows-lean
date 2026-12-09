module

public import JainFirst.Native.StripShiftQuotientTopology
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Compactness.Lindelof

/-! Any subtype of the actual native strip quotient is Lindelöf. The topology
used here is the original compactified-map quotient topology, not a topology
constructed from local gluing or regularity charts. -/

public section

open Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [SecondCountableTopology M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : Floer.StripData form) {L₀ L₁ : Set M}
  (input output : Floer.HamiltonianChord A L₀ L₁)

/-- Covers the full selected-index strata without assuming the stratum open
or closed in the old translation quotient. -/
theorem stripModuli_subtype_lindelof (S : Set (Floer.StripModuli input output)) :
    LindelofSpace S := by
  let : CompactSpace Floer.ChordInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let : SecondCountableTopology (Floer.Strip A input output) :=
    TopologicalSpace.secondCountableTopology_induced _ _
      (fun u : Floer.Strip A input output ↦ u.map)
  let q := stripPoint A input output
  have hq : IsQuotientMap q := isQuotientMap_stripPoint A input output
  have hPre : IsLindelof (q ⁻¹' S) := HereditarilyLindelofSpace.isLindelof _
  apply isLindelof_iff_lindelofSpace.mp
  rw [← Set.image_preimage_eq S hq.surjective]
  exact hPre.image hq.continuous

end JainFirst.NativeInterface.V2

/-- info: 'JainFirst.NativeInterface.V2.stripModuli_subtype_lindelof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stripModuli_subtype_lindelof
