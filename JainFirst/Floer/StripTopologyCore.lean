module

public import JainFirst.Floer.StripCore
public import Mathlib.Topology.ContinuousMap.Compact

/-! The unchanged compactified-map and quotient topologies for native strips. -/

@[expose] public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (A : Floer.StripData form) {L₀ L₁ : Set M}
  (input output : Floer.HamiltonianChord A L₀ L₁)

/-- Strip topology is fixed by its actual compactified map, before taking the quotient. -/
instance stripTopology : TopologicalSpace (Floer.Strip A input output) :=
  .induced (fun u ↦ u.map) inferInstance

/-- The topology on the translation quotient is the native quotient topology. -/
@[no_expose] instance stripModuliTopology : TopologicalSpace (Floer.StripModuli input output) :=
  inferInstanceAs (TopologicalSpace (Quotient (Floer.stripTranslation input output)))

/-- Canonical native translation-quotient point. -/
@[no_expose] def stripPoint (u : {u : Floer.Strip A input output // u.Nonstationary}) :
    Floer.StripModuli input output := Quotient.mk (Floer.stripTranslation input output) u

end JainFirst.NativeInterface.V2
