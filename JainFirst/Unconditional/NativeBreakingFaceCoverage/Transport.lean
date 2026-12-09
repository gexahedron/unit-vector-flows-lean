module

public import JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-! No change in coverage is introduced by the equality transports in the
explicit native-to-strip dictionary. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeBreakingFaceCoverage

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false

variable {E H M T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A A' : StripData form} {L₀ L₀' L₁ L₁' : Set M}
  {i m o : HamiltonianChord A L₀ L₁}
  (u : {s : Strip A m o // s.Nonstationary}) (v : {s : Strip A i m // s.Nonstationary})

/-- The selected collar is transported along literal pair data equalities,
with the same parameter and parameter bound. -/
theorem eventually_collar_transport
    (hA : A = A') (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    (g : T → {s : Strip A i o // s.Nonstationary}) (p : T → Prop)
    (hcover : ∀ s : ℕ → StripModuli i o, ModuliBrokenConverges A s u.val v.val →
      ∀ᶠ n in atTop, ∃ t, p t ∧ JainFirst.NativeInterface.V2.stripPoint A i o (g t) = s n)
    (s : ℕ → StripModuli (chordTransport hA h₀ h₁ i) (chordTransport hA h₀ h₁ o))
    (hs : ModuliBrokenConverges A' s
      (nonstationaryTransport hA h₀ h₁ u).val (nonstationaryTransport hA h₀ h₁ v).val) :
    ∀ᶠ n in atTop, ∃ t, p t ∧
      JainFirst.NativeInterface.V2.stripPoint A' _ _ (nonstationaryTransport hA h₀ h₁ (g t)) = s n := by
  subst hA h₀ h₁
  exact hcover s hs

end JainFirst.Unconditional.NativeBreakingFaceCoverage

/-- info: 'JainFirst.Unconditional.NativeBreakingFaceCoverage.eventually_collar_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeBreakingFaceCoverage.eventually_collar_transport
