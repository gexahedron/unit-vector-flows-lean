module

public import JainFirst.Unconditional.NativeLimitUniqueness.Density
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessBodyMass
public import JainFirst.Pairwise.NativeTrineSliceClosenessBodyMass

/-!
# Concrete native readings used by designated limit uniqueness

The physical compact-mass interface is proved here for both geometries of the
paper by their existing native body-mass theorem. The accepted native one-level
and positive-face readers retain the exact original centres and energy; those
are consumed in `StripNative`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The actual ordinary-stage branes satisfy compact-mass readback, including
stage zero and arbitrary Hamiltonian pair data. -/
theorem ordinary_compactMassReadback
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {A : StripData (sphereProductForm (Dart E))} :
    CompactMassReadback A G.vertexConstraint (Pairwise.edgeStage stage) := by
  intro i o i' o' w v h K hK hKS
  exact Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinary_compactBodyMass_of_values
    G φ w v h K hK hKS

/-- The actual local-trine branes satisfy the same physical mass readback. -/
theorem trine_compactMassReadback
    {A : StripData trineProductForm} :
    CompactMassReadback A Pairwise.TrineAmbient.globalTrine Pairwise.TrineAmbient.globalEquators := by
  intro i o i' o' w v h K hK hKS
  exact Pairwise.TrineAmbient.tendsto_trine_compactBodyMass_of_values w v h K hK hKS

end JainFirst.Unconditional.NativeLimitUniqueness
