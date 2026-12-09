module

public import JainFirst.Floer.V4.Nonbypass
public import JainFirst.Reduction
import all JainFirst.Floer.V4.GraphCountConstruction

/-!
# The checked reduction and the unfilled literature-to-model bridge

The existing V4 root uses actual Hamiltonian chords and polygon moduli in the
specified sphere product. It still assumes much more than the paper's individual
literature citations. This file therefore retains its original, explicit premise
`Floer.V4.CountLevelConstruction`; it does not rename it `CitedFloerTheory`.

The requested citations-only implication is not proved here. The source audit in
`paper_faithful_map.md` records the missing geometric identifications separately
from the checked algebraic and graph-theoretic implications.
-/

public noncomputable section

namespace JainFirst.PaperFaithful

universe u v

/-- The unchanged Jain target follows from the OPEN V4 simultaneous chord construction.
This is a conditional reduction, not a proof from only the cited literature statements. -/
theorem jainFirstConjecture_of_openChordConstruction
    (h : Floer.V4.CountLevelConstruction) : JainFirstConjecture.{u, v} :=
  jainFirst_of_weightedSphereIntersection (Floer.V4.weightedSphereIntersection_of_countLevel h)

end JainFirst.PaperFaithful
