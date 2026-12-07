module

public import JainFirst.Unconditional.NativeTrineEquationPassage.Main

/-!
# The retained local-S principal-limit action

This module closes the exact same-sequence conclusion of blueprint action
`ordinary-low-dimensional-compactification--trine-equation-passage`.
`F` and `aL` are supplied before the local energy threshold is chosen:
the datum remains literally `F.data aL`. In particular, these theorems
apply to any common initial packet already retained by the ordinary
compactness consumers; no packet selector is invoked and no weight is
reduced.

`retained_principalEquationPassage` uses the caller's original full
chords, strip sequence, translations, finite exceptional set and locally
uniform limit. Its `PrincipalLimit` conclusion is the existing definition
from `EquationPassage.Interfaces`: locally uniform map convergence,
smoothness on the punctured closed strip, the original interior Floer
equation, both original boundary conditions, and locally uniform
convergence of every target-chart derivative. No part of that conclusion
is supplied as an input. Only the requested upgrade is consumed; no
subsequence is extracted in this theorem.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineEquationPassage

open JainFirst.Floer JainFirst.Pairwise.TrineAmbient JainFirst.StripCompactness
  JainFirst.Unconditional.EquationPassage

set_option autoImplicit false

/-- The complete equation-passage theorem applies to the identical
already retained local datum, for every supplied family and parameter. -/
theorem retained_equationPassageAt {epsilon : ℝ}
    (F : TrineKleinHilbertHeightFamily epsilon) (aL : JainFirst.Analysis.HilbertParameters) :
    ∃ eta > (0 : ℝ), EquationPassageAt (F.data aL) globalTrine globalEquators eta :=
  equationPassageAt (F.data aL)

/-- **The original local-S equation-passage action.** One local energy
threshold works for every fixed-ended sequence, every choice of
translations, every finite exceptional set and every supplied locally
uniform limit. The limit is upgraded on that same translated sequence. -/
theorem retained_principalEquationPassage {epsilon : ℝ}
    (F : TrineKleinHilbertHeightFamily epsilon) (aL : JainFirst.Analysis.HilbertParameters) :
    ∃ eta > (0 : ℝ),
      ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
        (u : ℕ → Strip (F.data aL) input output) (c : ℕ → ℝ) (Z : Finset ℂ),
        WindowEnergySmall eta (fun m ↦ (u m).longitudinalShift (c m)) Z →
          ∀ v : ℂ → TrineProduct,
            TendstoLocallyUniformlyOn
              (fun m ↦ ((u m).longitudinalShift (c m)).complexMap) v atTop
              (complexStrip \ (Z : Set ℂ)) →
            PrincipalLimit (F.data aL) globalTrine globalEquators
              (fun m ↦ (u m).longitudinalShift (c m)) Z v := by
  obtain ⟨eta, heta, hpass⟩ := retained_equationPassageAt F aL
  refine ⟨eta, heta, ?_⟩
  intro input output u c Z hwin v hval
  exact (hpass input output (fun m ↦ (u m).longitudinalShift (c m)) Z hwin).1 v hval

end JainFirst.Unconditional.NativeTrineEquationPassage
