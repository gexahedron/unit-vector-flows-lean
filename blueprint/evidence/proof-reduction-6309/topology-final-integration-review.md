# Final topology integration review on main 5540

Reviewer: `reduction_audit`, 11 December 2026.
Integration parent: `5540b7a7cd6707adc3952da36af914702e7d9579`.

## Decision

**PASS for the topology reduction and its integrated dependency replay.**
The peer #308 coverage retirements are handled correctly: the topology is
assembled at `cylindrical-comparison--identify-end-complexes` from both
original raw supplier chains. No mathematical or dependency defect was
found in this replay.

The current integrated graph has **652 active actions: 609 proved and
43 Open**. The isolated topology step, after the other reviewed changes,
is **653 / 609 / 44 -> 652 / 609 / 43**. It retires one Open action,
introduces no action and changes no surviving status. The separately
reviewed proper-ray promotion is not credited to this topology step.

## Independent checks

I reconstructed the complete 653-action pre-topology graph from the
current graph and `proof-reduction-6309-topology-before.json`, then
recomputed dependencies independently of the migration helper.

- Both graphs are acyclic and have no missing prerequisites.
- Every surviving node has exactly its previous transitive prerequisite
  set with only `parameter-convergence-topology` removed. There is no
  additional lost or introduced ancestor in this integrated replay.
- All 652 active actions remain in the final theorem's dependency closure.
- Every surviving statement, status, witness and conditional premise is
  unchanged across the topology step. The explicitly documented
  convergence-chronology edits preserve the original physical conditions.
- The retired topology statement and full assumption text agree exactly
  with the reviewed original action and remain archived.
- All eight bound local Lean source files still match their reviewed
  SHA256 values.

I separately re-expanded the complete archived coverage records through
current active suppliers. The composition coverage has a nine-action
surviving frontier and end-breaking coverage has a ten-action frontier;
**both frontiers are contained in the common consumer's prerequisite
closure**. The new guard in `migrate_topology.py` checks this substantive
condition rather than merely checking that the historical records exist.
For this replay its archive expansion correctly includes the seven
coordinate/frame/gauge/phase retirements already adopted by this package.

All seven original direct topology prerequisites remain reachable at the
common assembly. In addition, both H physical-jet actions, varying-H
parameter equation passage, ordered extraction, bubble extraction and
exclusion, full class conservation, actual chain-index identity, no-loss
energy, raw class addition and native parameter-section realization remain
reachable with their original Open statuses. The accepted complete
proper-ray contract remains reachable too.

## Mathematical fit after the peer merge

The peer coverage deductions supply physical reconstruction and the same
chosen raw corrections. The new proof uses that reconstruction before
constructing neighborhoods, retaining parameter, canonical component
readings, jets, total energy and original relative-class conditions.
The inherited references to an earlier topology are replaced by the
explicitly documented proof order; the original scopes remain archived.

Native proper escape still uses the open locally-real locus and the
arbitrary-map interior/end exclusion. It does not assume the enlarged
space. Physical limit uniqueness still uses exact preglue exteriors and
splices before the existing bounded-centre comparison. The native
convergence equivalence still applies extraction and the original
unbroken theorem only on its retained subsequence. The native tau=0
stratum remains unchanged. Thus none of the peer retirements introduces
circularity into the collar assembly.

I also read the current paper's revised topology passage: it first defines
physical convergence, performs converse gluing, then constructs the
metrizable compactification from punctured collars. The original boundary
charts are discussed afterward. This is the required mathematical order.

This review is not a new H-specific Lean compilation or acceptance claim.
The independent mathematical review and exact source bindings remain the
basis for the direct deduction. The inherited “verbatim” labels have now
been corrected to describe the recorded chronology edits accurately.
Root records the document and publication validation separately; those
editorial checks do not alter this mathematical acceptance.

## Reproducible mathematical snapshot

The SHA256 below covers all active nodes sorted by ID, restricted to
`id`, `title`, `statement`, `assumptions`, `needs`, `status`, `witnesses`,
`conditionalOn`, and `files`, with sorted JSON keys and compact separators.
It excludes evidence labels, rendering and publication metadata.

`d981fb07ef20d02bac50fa4eb29c31d5cd97f900a96a2aa25671dbf8936b8814`
