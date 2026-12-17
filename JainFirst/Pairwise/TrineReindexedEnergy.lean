module

public import JainFirst.Pairwise.TrineReindexedModuli
public import JainFirst.Unconditional.PSS.NaryFilteredCounts

/-! Literal reindexing between the trine and three sphere coordinates
preserves geometric energy on the actual translation quotient. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineReindex

open Floer Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable (D : StripData trineProductForm)
  {x y : HamiltonianChord (piData D) (piLabels false) (piLabels true)}

/-- Reindexing preserves the geometric energy of a native translation class. -/
theorem moduliHomeomorph_energy (q : StripModuli x y) :
    (moduliHomeomorph D q).energy = q.energy := by
  induction q using Quotient.inductionOn with
  | h u => exact tupleStrip_energy D u.val

/-- The actual isolated fibres in an energy window are homeomorphic under
coordinate reindexing. No regularity or finiteness hypothesis is used. -/
def filteredIsolatedStripHomeomorph (B : ℝ) :
    FilteredIsolatedStrip B x y ≃ₜ
      FilteredIsolatedStrip B (tupleChord D x) (tupleChord D y) :=
  (isolatedStripHomeomorph D).subtype fun q ↦ by
    change q.val.energy ≤ B ↔ (moduliHomeomorph D q.val).energy ≤ B
    rw [moduliHomeomorph_energy]

/-- Evaluation of the filtered homeomorphism is the original native
quotient homeomorphism; only the energy proof is added. -/
theorem filteredIsolatedStripHomeomorph_val (B : ℝ)
    (q : FilteredIsolatedStrip B x y) :
    (filteredIsolatedStripHomeomorph D B q).val.val =
      moduliHomeomorph D q.val.val := rfl

/-- Finiteness transports within the energy window, independently of the
size of the unfiltered isolated fibre. -/
theorem finite_filteredIsolatedStrip_iff (B : ℝ) :
    Finite (FilteredIsolatedStrip B x y) ↔
      Finite (FilteredIsolatedStrip B (tupleChord D x) (tupleChord D y)) :=
  (filteredIsolatedStripHomeomorph D B).toEquiv.finite_iff

end JainFirst.Pairwise.TrineReindex
