# Nine fewer open actions: homotopy deductions and proper-ray acceptance

## Result and attribution

This contribution reduces the current proof plan from **52 to 43 Open actions**,
with no new obligations. It retires eight separately listed deductions and
accepts the existing proper-ray implementation after fresh compilation and
independent original-contract review. The final active graph has **652 actions,
609 Proved, 43 Open, zero Conditional, and 1,583 dependency arrows**.

| Snapshot | Active | Proved | Open | Conditional |
| --- | ---: | ---: | ---: | ---: |
| Initial source review, `87902d293203e075fdf8d377aa7db3c0acc51da7` | 665 | 608 | 57 | 0 |
| Integration baseline, `5540b7a7cd6707adc3952da36af914702e7d9579` | 660 | 608 | 52 | 0 |
| This contribution | 652 | 609 | 43 | 0 |

The five intervening retirements belong to [PR #308](https://github.com/gexahedron/unit-vector-flows-lean/pull/308),
not to this contribution. The subsequent root-junction additions in
[PR #290](https://github.com/gexahedron/unit-vector-flows-lean/pull/290) are also
preserved. All reviewed homotopy donors, topology donors, proper-ray sources,
dependency pins and acceptance gates are unchanged between the source-review
snapshot and the integration baseline.

The proper-ray construction belongs to Quadradot's
[issue #270](https://github.com/gexahedron/unit-vector-flows-lean/issues/270).
This contribution supplies coordinated fresh validation, independent acceptance
and the resulting status update. The other eight changes are reviewed
mathematical proof-plan reductions; they are not eight newly compiled Lean
application wrappers.

## Exact actions removed from the unfinished plan

The first eight rows have the prefix `continuation-homotopies--`.

| Action | Result | Reason |
| --- | --- | --- |
| `composition-coordinates` | Retired as a separate task | Uniform inverse coordinates, reverse traces and weighted membership follow from the existing generic results for the same chosen tube. |
| `end-breaking-coordinates` | Retired as a separate task | The same argument applies with the original displacement parameter and full chords retained. |
| `composition-neck-continuous-frames` | Retired as a separate task | One canonical splice anchored at the fixed matching chord has the required full first-jet continuity. |
| `end-breaking-neck-continuous-frames` | Retired as a separate task | The canonical end splice already has a fixed midpoint; its exact exterior formulas and component derivative tails give the required continuity. |
| `composition-source-identifications` | Retired as a separate task | The existing nearby-projection construction gives the original weighted source gauges and their full first spatial derivatives. |
| `end-breaking-source-identifications` | Retired as a separate task | The same construction uses the original moving boundary and the same selected frames. |
| `end-breaking-phase-slice` | Retired as a separate task | Full-fibre naturality and the exact off-window frame ratio identify the physical test with one nonzero continuous linear functional on the original source. |
| `parameter-convergence-topology` | Retired as a separate task | Construct the original punctured collars first, prove physical reconstruction and uniqueness, then apply the existing collar-topology construction. |
| `generic-topology--proper-ray` | Open → Proved | The exact original contract passes fresh owned-root compilation, exhaustive executable audit and independent evidence review. |

The original records are preserved in `blueprint/atomic/history/` and the
atomic catalogue. The full inherited topology statement and assumptions are
retained, with the superseded proof-order sentence explicitly identified.

## Why these are reductions rather than hidden new premises

The mathematical suppliers of all eight deductions remain in the graph.
Independent integration review recomputed the transitive prerequisites of
every surviving action: each is exactly its baseline set minus the eight
retired deductions. No unrelated prerequisite disappears and no replacement
action is introduced. The uniform frame constructors, preglue estimates,
inverse estimates, nonlinear remainders, physical convergence, small-value
uniqueness, extraction, energy, class and index obligations retain their
original statements and statuses.

The coordinate proof distinguishes uniform smallness of coordinate values
from membership in the original weighted Sobolev space. Reverse boundary
traces use the full tangent trace planes and the inverse theorem on the
Lagrangian boundary condition; they do not follow from a forward inclusion
alone. Weighted membership uses the same full endpoint chords, their decay
beyond the original weight, and the zero identity of the inverse coordinates.

For composition frames, a neck-dependent midpoint cannot be used as the fixed
anchor in the generic smooth-readout theorem. The chosen canonical splice is
instead anchored at the fixed matching chord before the corrections are
selected. Removing the varying midpoint normalization multiplies the frame by
an orthogonal matrix constant in the source variable, preserving the original
spatial bounds. The source-gauge argument controls the full first spatial jet,
including inverse coefficients, rather than only continuous matrix values.

The phase calculation identifies the entire coordinate ball on the compact
phase support. Equality at the preglued centre alone would not suffice.
The relative shear is the identity on that support for every admitted
displacement; the same gauges give continuity in the dual norm. Neither the
central component nor the displacement parameter is phase-normalized.

The topology proof uses physical strip convergence before choosing a topology
on the enlarged space. The native stratum includes parameter zero; identity
solutions are not removed from it. Proper escape is proved in the original
solution topology from the nonstationary escaping component, using an open
union of real solution charts. Literal reconstruction of every prescribed
tail and comparison of the original preglued maps prove uniqueness of the
represented limits. Existing collar results then give the topology,
Hausdorffness, compactness and metrizability. This avoids assuming boundary
charts to prove the topology needed to construct those charts.

Because PR #308 had already retired the two homotopy coverage actions, the
topology migration explicitly resolves both complete archived supplier chains
through the current catalogue. All nine composition suppliers and all ten
end-breaking suppliers reach the common surviving assembly. The migration
rejects a partial retirement, a missing archived supplier or a dependency
cycle; merely finding an archived action name is insufficient.

## Evidence and reviews

| Subject | Primary records |
| --- | --- |
| Uniform coordinates, frames, source gauges and phase | [root-review.md](root-review.md), [homotopy-frames-source-review.md](homotopy-frames-source-review.md), [homotopy-source-bindings.json](homotopy-source-bindings.json) |
| Independent coordinate and frame/phase review | [coordinates-independent-review.md](coordinates-independent-review.md), [frames-phase-independent-review.md](frames-phase-independent-review.md) |
| Topology mathematics and source bindings | [homotopy-topology-review.md](homotopy-topology-review.md), [homotopy-topology-source-checks.json](homotopy-topology-source-checks.json) |
| Independent topology reviews | [topology-independent-review.md](topology-independent-review.md), [topology-final-integration-review.md](topology-final-integration-review.md) |
| Final integration review | [final-integrated-review.md](final-integrated-review.md), [final-integrated-review.json](final-integrated-review.json) |
| Exact migrations and count changes | [migration.json](migration.json), [proper-ray-promotion.json](proper-ray-promotion.json), [topology-migration.json](topology-migration.json) |
| Proper-ray acceptance | [proper-ray-acceptance.md](proper-ray-acceptance.md), [proper-ray-verification.json](proper-ray-verification.json), [proper-ray-evidence.zip](proper-ray-evidence.zip) |
| Standard blueprint validation | [blueprint-build.json](blueprint-build.json), [blueprint-build.txt](blueprint-build.txt) |
| Paper compilation and reference locations | [paper/build-provenance.json](paper/build-provenance.json), [paper/reference-reindex-review.json](paper/reference-reindex-review.json) |
| Manuscript and rendered-page review | [manuscript-independent-review.md](manuscript-independent-review.md), [paper/pdf-review.md](paper/pdf-review.md) |
| External reuse assessment | [external-reuse-review.md](external-reuse-review.md), [external-source-bindings.json](external-source-bindings.json) |

The earlier `final-seven-integration-review` records the first, pre-rebase
seven-action result. The final integrated review separately records the full
replay on `5540b7a7`; the earlier evidence is retained as history.

### Proper-ray executable evidence

[Run 48751392686](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48751392686)
freshly compiled the six owned implementation modules and their exhaustive
audit with the unchanged `tools/lean/local_ci.py` gate. The source commit is
`87902d293203e075fdf8d377aa7db3c0acc51da7`; the separate controller commit is
`39d76f100ec036eaaa8bb1d3b7d9e0766e6cdb07`. These roles are not conflated.
Every relevant source/configuration file still matches the integration base.

Independent acceptance verifies 42 fresh output files, 52 borrowed helper
files, 104 project import hash references and all 117 actual-origin
declarations. The 67 required public declarations and 18 expanded definitions
match the original contract; recursively collected axioms are limited to
`propext`, `Classical.choice` and `Quot.sound`. The original exact strict-tail
identities and original-time selector are included. No eventual injectivity
or continuous selector hypothesis has been added.

The durable archive has SHA-256
`5869e6cf1c1f69c70c628ff1ae655195eeba92183008c6233b80ed369c039dca`.
It is retained here so acceptance does not depend on remote artifact expiry.
The four existing helper modules were borrowed after input verification;
this evidence does not claim a fresh whole-project compilation. External
Mathlib/toolchain artifacts are pinned in the hosted receipts but are not
included for local rehashing in this scoped archive. The acceptance report
states that limit explicitly.

## Manuscript and external reuse

The manuscript gives the actual coordinate, frame, phase and topology
arguments. It fixes the direction of the relative shear, specifies the
cutoff normalization behind the numerical tail bound, and uses standard
Lagrangian-boundary, covector-field and weighted-Sobolev terminology.
The abstract's existing local finite-count strategy is retained; no broader
square-zero theorem is introduced. All existing labels and bibliography
keys are preserved, and all 88 manuscript reading locations are rechecked
against the regenerated PDF. Frozen node, panel and area positions are
unchanged; arrows use the existing shared router.

The external search inspected pinned revisions of
`google-deepmind/formal-papers` and `FormalCommons/symplectic-geometry`.
PaperLib's abstract real-line classification does not supply the original
curve's exact tail identities and selector. FormalCommons' closed-surface
energy theorem does not supply the cap, actual strip-energy comparison,
Hamiltonian-curvature terms or full class/index attachment needed here;
it also uses a different Lean version. Those adapter costs prevent an honest
additional retirement from these candidates. Source paths and revisions are
recorded in the external review.

The remaining 43 actions include the actual moving-boundary index attachment,
actual continuation energy, uniform sliced inverses, nonlinear estimates,
class/energy conservation and physical small-value uniqueness. This package
does not assert that the full Jain proof is unconditionally formalized.
