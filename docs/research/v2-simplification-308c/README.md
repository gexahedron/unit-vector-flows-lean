# V2 simplification: finite strip operators and the graph endpoint

Initial source reviewed: `3367d65f2473ad7ed8255f26ec801dfd400715b0`.
Coordination: issue #161. Work is isolated on
`codex/v2-simplification-20261209-308c`.

## Main reduction under validation

The graph induction needs only the inclusion `ker d ⊆ range d` for each
finite strip-count operator. Its propagation through an upper triangular
operator uses the off-diagonal identity and the original one-sided
continuation homotopy. The diagonal operators need not square to zero.

The additive `RawStripExactness`, `RawFiniteStageCountEndpoint` and
`RawGenericFiniteEndpoint` sources preserve the original actual native
stage counts, coefficient field, generic circulation, complete finite
carriers, exponents, selected edge comparisons and final-Hamiltonian
condition. They remove only the stage-square field of the final witness.
The original interfaces and all peer proofs are preserved.

**This checkpoint is research source, not compiler or mathematical
acceptance.** Fresh strict compilation, an exhaustive originating-declaration
axiom audit and independent complete-contract review are pending. It does
not assert the existence of the remaining geometric count witnesses or a
completed formal proof of Jain's conjecture.

## Analytic scope being checked

The cross-block identity comes from ordinary index-two strips between
different planar end fibres; a bubble would leave a nonpositive-index
strip chain, while its distinct exterior generators force a positive-index
level. Continuation intertwining identities and their one-sided homotopies
use parameter dimensions in which bubbles leave negative expected
dimension. These arguments require compactness and bubble exclusion,
but not gluing of excluded discs.

The local four-generator vertex calculation still needs its Maslov-two
boundary identity. We are also checking whether one diagonal coefficient
of that identity suffices, using the existing factor-swap and antipodal
reversal relations. No local boundary identity is claimed constructed.

Independently selected ordinary and cylindrical end data must still be
connected by actual one-sided retractions. Intertwining maps alone do not
transfer the kernel-to-range inclusion. Both compact round-trip families
and the moving cylindrical round trip remain in the analytic contract.

The active blueprint already contains 791 nodes, the ancestor closure of
the target in the larger 1293-record catalogue. Its 502 other records are
already outside the active proof. They are not new simplification savings.
All active statuses, contracts, claims and frozen positions are unchanged
at this checkpoint. The main savings, if accepted, concern restricting
ordinary index-two gluing and compactification to the local vertex datum,
not declaring those geometric constructions proved.

## Other reviewed simplifications

* The existing universal localization and finite-count specialization
  support doing the vertex coefficient calculation once, then specializing
  to any nonzero characteristic-two zero-sum triple. The existing
  `PolynomialCirculation` construction permits one variable over F2.
* Direct conjugacy of the actual symmetry-related linearized operators
  replaces the manuscript's isolated-orbit detour. The accepted older Lean
  route remains available; this is not counted as a closed action.
* External Lean projects were inspected for actual theorem hypotheses,
  dependencies and adapters. None of the inspected Floer libraries supplies
  the remaining native gluing and compactification constructions outright.
* The recorded failure of a uniform inverse bound in the original measured
  disc norm is an obstruction to that analytic interface, not a refutation
  of the geometric manuscript. A local disc-gluing obligation remains.

The manuscript revision and complete review notes will be added to this
branch before it is offered as a finished simplification.
