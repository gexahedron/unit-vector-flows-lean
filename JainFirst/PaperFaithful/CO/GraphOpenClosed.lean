module

public import JainFirst.PaperFaithful.CO.GraphMaps
public import JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.Floer.V2.Perturbations

/-!
# The graph open-closed count and its quantum output constraints

CE08 (construction-existence): specialize the native all-input count to the critical
torus pullback of the same graph datum `D`. A quantum output indexed by `a` is constrained
on the complementary factors. This pins the opposite Morse-cell convention, instead
of allowing the output incidence family to be chosen independently of the quantum basis.

AD10 (adaptation): square-zero and the OC boundary identity are still open. The same
fixed source character supplies every weight, including the open-end normalization.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false

/-- CE08, construction-existence: the complementary-factor incidence cycle for an
actual quantum output. Its codimension is twice the number of complementary factors. -/
def quantumOppositeIncidence {ι : Type} (pole : ι → UnitSphere) (a : QuantumCell ι) :
    Set (ι → UnitSphere) := {x | ∀ i, i ∉ a → x i = pole i}

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance graphOCSourceGenerators :
    ∀ X Y : V2.Label, Fintype ((sourceGeometry G D).Generators X Y) :=
  fun X Y ↦ inferInstanceAs (Fintype (D.Generators (some X) (some Y)))

variable (fS : PositiveRigidFiniteness (sourceGeometry G D))
  (hS : V3.CountParity (sourceGeometry G D) fS)
  (hbS : WeightedBoundary (sourceGeometry G D) fS (sourceCharacter G q βV βE))
  (pole : Dart E → UnitSphere) (P : DiscChoices (sourceGeometry G D))
  (fOC : OpenClosedFinite (sourceGeometry G D) .torus P (quantumOppositeIncidence pole))
  (hsq : HochschildSquare (sourceGeometry G D) .torus (sourceCategory G q βV βE D fS hS hbS))
  (hbOC : OpenClosedBoundary (sourceGeometry G D) .torus P (quantumOppositeIncidence pole)
    (sourceCharacter G q βV βE) fOC (sourceCategory G q βV βE D fS hS hbS))

/-- CE08, construction-existence: the ACTUAL graph OC, on the explicit source Hochschild
homology, with the quantum output cells and all weights fixed by the same datum. -/
abbrev graphOpenClosed :=
  openClosed (sourceGeometry G D) .torus P (quantumOppositeIncidence pole)
    (sourceCharacter G q βV βE) fOC (sourceCategory G q βV βE D fS hS hbS) hsq hbOC

end JainFirst.PaperFaithful.CO
