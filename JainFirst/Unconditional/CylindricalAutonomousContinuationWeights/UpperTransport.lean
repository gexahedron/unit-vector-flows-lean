module

public import JainFirst.Floer.ContinuationCore

/-! Equality transport of only the upper boundary membership proof.
The original Hamiltonian data, square map and both full paths are unchanged. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {B : StripData form} {Llo Lhi Lhi' : Set M}

def retagUpperChord (h : Lhi = Lhi') (_z : HamiltonianChord B Llo Lhi) :
    HamiltonianChord B Llo Lhi' :=
  ⟨_z.val, _z.property.1, h ▸ _z.property.2.1, _z.property.2.2.1, _z.property.2.2.2⟩

@[simp] theorem retagUpperChord_val (h : Lhi = Lhi') (z : HamiltonianChord B Llo Lhi) :
    (retagUpperChord h z).val = z.val := rfl

def retagUpperStrip (h : Lhi = Lhi') {x y : HamiltonianChord B Llo Lhi}
    (_u : Strip B x y) : Strip B (retagUpperChord h x) (retagUpperChord h y) where
  map := _u.map
  atOutput := _u.atOutput
  atInput := _u.atInput
  atLower := _u.atLower
  atUpper z := h ▸ _u.atUpper z
  smooth := _u.smooth
  equation := _u.equation
  finiteEnergy := _u.finiteEnergy

@[simp] theorem retagUpperStrip_map (h : Lhi = Lhi') {x y : HamiltonianChord B Llo Lhi}
    (u : Strip B x y) : (retagUpperStrip h u).map = u.map := rfl

end JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperChord_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperChord_val

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperStrip_map
