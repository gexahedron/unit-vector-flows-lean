module

public import JainFirst.NativeInterface.V2.StripSpaces
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Congruence of the unchanged weighted Cartesian raw strip jet.
Both derivatives are within the original closed strip. No extension,
smoothness, boundary margin or new domain is assumed. -/

@[expose] public noncomputable section

open Set

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equality on the same closed strip gives equality of its value and
both within-derivative slots, with exactly the original weight. -/
theorem stripJet_eqOn_closedStrip_of_eqOn
    (δ : ℝ) {ξ η : ℝ × ℝ → E} (h : EqOn ξ η Floer.closedStrip) :
    EqOn (stripJet δ ξ) (stripJet δ η) Floer.closedStrip := by
  intro z hz
  have hd : fderivWithin ℝ ξ Floer.closedStrip z =
      fderivWithin ℝ η Floer.closedStrip z :=
    fderivWithin_congr' h hz
  simp only [stripJet,h hz,hd]

end JainFirst.NativeInterface.V2

/-- info: 'JainFirst.NativeInterface.V2.stripJet_eqOn_closedStrip_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stripJet_eqOn_closedStrip_of_eqOn
