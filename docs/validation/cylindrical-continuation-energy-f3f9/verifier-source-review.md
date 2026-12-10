# Independent source review of the evidence verifier

Reviewer: Astra final-review agent, independently of the proof author and of the
agent responsible for the verifier's targeted checks.

Scope: **source review only**. This is not a successful compiler run, a review of
an actual hosted evidence packet, or mathematical acceptance of the action. The
action must remain Open until those separate requirements are satisfied.

## Reviewed identity

The reviewed verifier is `verify_evidence.py` in this directory, SHA-256
`982b435913ed8572365fd02dc1daacf93af5efacc59afc8ce67b288d487a86e2`.
Its intended proof source is commit
`07d3ba1ec220978535e96ead74558b5f1132b2bd`, with the seven implementation
modules and `Audit.lean` recorded in `source-review-hashes.json`. I independently
checked that the current bytes of all eight sources agree with that record and
with the published source. The original action is preserved in
`original-action.json`.

The verifier's pinned raw-expression decoder is
`docs/validation/continuation-breaking-value-uniqueness-573d/lean_expr_dag_v1.py`,
SHA-256
`8bd6e5cc13519f7c84118eaf1fb8856ab5dee2ce3115c0090707b62288e433ab`.
The actual decoder bytes match this pin. The declared cache/compiler identity
recomputes to ABI `46bc52e7df9951794fac271d46a5013a`.

## Finding

**PASS for the reviewed source scope: no blocking verifier defect found.**
The verifier's expected schema agrees with the unchanged scoped compiler driver,
the dedicated workflow, and the actual exhaustive audit emitter. Its checks
require complete evidence for the original seven implementation origins, all
eight fresh roots, and all seventeen required public theorem heads.

This finding does not predict that the new Lean sources will compile or that a
future hosted packet will pass. It does not authenticate an artifact's provider
or original download, and it does not replace review of the full elaborated
theorem types against the original action.

## Checks reviewed

The extracted artifact inventory is exact: every file and directory must be
accounted for, every byte size and SHA-256 is recomputed, and extra files, empty
directories, symlinks, special files, and unsafe relative names are rejected.
JSON parsing rejects duplicate keys and non-finite numbers.

The verifier binds the archived source and control snapshots to an immutable,
full-length Git commit descending from the preserved base. It also compares
those snapshots with the current checked-out source bytes. It checks the exact
contribution manifest, the eight-root import relationships, the six pinned
controller/configuration hashes, and the workflow snapshot. The workflow event,
source SHA, run context, plan, success state, source hashes, and changed-path
inventory must agree.

The strict receipt checks require eight distinct roots, one compiler path and
binary hash, the pinned ABI, stable inputs, warning-as-error settings, and the
expected resource/options contract. Each root must have its complete six-facet
output set: `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, and
`.ir.sig`. These are the facets produced by the unchanged driver with its Lean
`-o` and `-i` invocation. The receipt logs and every archived fresh facet are
rehash-checked.

Owned imports must resolve into the fresh namespace. Their dependency receipts
must refer to already-verified owned roots and match all six actual archived
facets. This prevents a later owned root from using a stale implementation from
the borrowed namespace. Borrowed project facets are compared with the recorded
stable input inventory; the report explicitly distinguishes this from locally
rehashing borrowed binaries that are not in this evidence artifact.

The exhaustive-audit parser matches the actual emitter's sequence: recursive
axioms, raw type-expression nodes, complete public or private type, raw
definition-body nodes and body when appropriate, per-origin totals, and one final
total. It checks the actual origin of every declaration, including generated and
private declarations, rather than accepting a selected public-head list. All
seventeen required heads must have their expected theorem kind and origin. New
axioms and unsafe or partial declarations are rejected. Origin inventories,
declaration and definition counts, required-head counts, and the union of
recursive axioms must agree with the complete log.

Every declaration type and every definition body must have a complete serialized
Lean expression DAG. The pinned decoder rejects wrong constructor fields,
missing or forward references, cycles, unassigned nodes, and absent semantic
roots. Its closure check rules out term metavariables, universe metavariables,
free variables, and loose bound variables. Pretty-printed types and bodies must
also be present without elision. These checks preserve the raw expressions for
independent semantic review; they do not themselves prove that a theorem's
mathematical statement is the intended one.

## Targeted negative checks

A separate verifier-review agent ran twenty-five focused format and fail-closed
checks without changing the verifier. I inspected its saved results. They cover
duplicate/non-finite JSON, unsafe paths, changed and extra payloads, extra empty
directories, symlinks, wrong sizes, missing-artifact command-line behavior, open
term and universe DAGs, forward or cyclic edges, wrong fields, orphan nodes, and
missing roots. Valid minimal inventory and closed-DAG fixtures passed only their
respective format checks. The missing-artifact invocation exited unsuccessfully
and wrote no success report. These fixtures are not compiler or mathematical
evidence and are not a substitute for the hosted packet.

## Remaining acceptance boundary

The verifier deliberately reports
`provider_and_original_zip_authenticity_independently_verified: false`.
Before acceptance, the downloaded ZIP must separately be tied to the exact
successful hosted workflow/run/attempt and tested source, with the provider's
metadata and the actual downloaded bytes checked. Its extracted contents must
then pass this verifier unchanged. A reviewer must inspect the emitted complete
types and raw expression roots against the original full-family contract:
both selected one-way comparisons, both relative round trips for every
nonnegative neck, the original parameter balls and full endpoints, and all five
original prerequisites. The mathematical and paper-convention source reviews in
this directory are evidence for that comparison, not replacements for it.

At the time of this source review, no real completed hosted packet was available.
No executable evidence acceptance or action-status change is asserted here.
