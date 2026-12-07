module

public import JainFirst.Pairwise.NativeBrokenCollarParameterLimit
public import JainFirst.Unconditional.NativeBreakingFaceCoverage.Transport
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-! Strip-data equality transports preserve the injectivity of the already
existing original collar in the translation quotient. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeBreakingFaceParameterLimit

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false

theorem injective_stripPoint_transport {E H M T : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {A A' : StripData form} {L₀ L₀' L₁ L₁' : Set M}
    {i o : HamiltonianChord A L₀ L₁}
    (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    (g : T → {s : Strip A i o // s.Nonstationary})
    (hg : Injective (fun t ↦ JainFirst.NativeInterface.V2.stripPoint A i o (g t))) :
    Injective (fun t ↦ JainFirst.NativeInterface.V2.stripPoint A' _ _
      (nonstationaryTransport hA h₀ h₁ (g t))) := by
  subst hA h₀ h₁
  exact hg

end JainFirst.Unconditional.NativeBreakingFaceParameterLimit

/-- info: 'JainFirst.Unconditional.NativeBreakingFaceParameterLimit.injective_stripPoint_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeBreakingFaceParameterLimit.injective_stripPoint_transport
