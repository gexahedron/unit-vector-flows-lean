# Independent evidence acceptance checker

`validate_evidence.py` independently checks the exact-source compiler evidence
for PR 124 and `face-pregluing--disc-equation-continuity`. The author did not
write the exporter, common build driver, admission gate, or exhaustive Lean
audit. The checker imports none of them. Their independently reviewed bytes,
the compiler identity, the nine implementation origins, and the 44 required
public heads are pinned in the checker.

This checker was reconstructed after the execution host reset. The earlier
scratch-only checker was not durable; this version, its tests, and its separate
review now belong to the repository evidence. The reconstruction preserves the
original acceptance requirements. `review-validator.md` records a second
agent's independent review of the recovered implementation against the actual
producer sources and failed-run evidence.

The later cache-only workflow pin change has a separate
[independent review](workflow-pin-update-review.md). Only that reviewed workflow
digest and its provenance comment changed in the validator; the common controls,
fresh compilation and origin checks, and 27-test suite remain unchanged.

## Inputs and invocation

Supply independently retrieved GitHub run, jobs, current PR, integration commit,
and artifacts API responses, the original downloaded artifact ZIP, and the
official full job log. Do not substitute JSON copied from the packet for those
independent API inputs. The expected mathematical source SHA is an explicit
argument chosen independently of the producer's manifest.

```bash
python3 blueprint/evidence/disc-equation-continuity-31c2/checkers/validate_evidence.py \
  --repo /path/to/owned/repository \
  --head EXACT_MATHEMATICAL_SOURCE_SHA \
  --run-api /path/to/run-api.json \
  --jobs-api /path/to/jobs-api.json \
  --pr-api /path/to/pr-api.json \
  --integration-api /path/to/integration-api.json \
  --artifact-api /path/to/artifacts-api.json \
  --job-log /path/to/job.log \
  --artifact-zip /path/to/artifact.zip \
  --report /path/to/independent-review.json
```

The repository must have the designated source, executed integration, actual
checked base, event base, and original claim Git objects. The source and control
files in its working tree must equal the executed bytes. A later checkout is
allowed only when it descends from the tested head and its committed difference
is confined to this contribution's evidence directory. Such a delivery commit
is separately identified and is never represented as the executed source.

The event base, actual first parent of the executed integration, and current PR
base may differ. The official job log, integration API response, and actual Git
object must agree on the integration and its ordered parents. The event base
must be a Git ancestor of the actual checked base. The checker deliberately
does not replace that comparison with equality to the current PR base.

Exit zero and `accepted: true` mean that every implemented evidence gate passed.
Any failed, incomplete, unavailable, malformed, or mismatching input produces a
nonzero exit and an explicit rejection report. The checker never modifies
GitHub, the original action, blueprint status, or proof sources.

## Acceptance requirements

The checker verifies:

- The exact repository, PR, source branch/head, workflow identity, successful
  run attempt and check job, required steps, integration parents, and official
  fresh-build command.
- The independently published ZIP digest and size; exact ZIP/tar membership;
  every archive and inventory hash and byte count; regular files and canonical
  paths; and identical inner and outer manifests.
- All ten owned roots, comprising nine implementation modules and Audit; the
  exact 18 source/configuration/control files at both source and integration;
  the independently pinned common gates, workflow, exporter, Audit and compiler
  configuration; and the original action's complete unchanged fields against
  its immutable claim.
- Ten successful fresh native compiler invocations with the warning gate and
  reviewed resource arguments, separate private outputs, exact source/compiler
  hashes, full log hashes, plausible fresh timestamps, and stable inputs.
  Every directly imported owned module and its private/server/IR companions
  must come from the earlier successful fresh invocation in that namespace.
  Initial inherited artifacts cannot include any owned-root basename.
- The full actual-origin audit, including private and generated declarations,
  all nine origin totals, all 44 required public heads with their exact owner
  and declaration kind, the aggregate counts, and recursive axiom dependencies
  confined to `propext`, `Classical.choice`, and `Quot.sound`.

Successful producer labels alone satisfy none of these requirements. The
compiler commands are checked against the unchanged common driver and gate;
the gate forwards to the pinned native compiler and repeats only the same
resource limits. It does not change proof-checking options.

## Regression tests

```bash
PYTHONDONTWRITEBYTECODE=1 python3 \
  blueprint/evidence/disc-equation-continuity-31c2/checkers/test_validator.py
```

All 27 tests passed on 2026-12-08. They cover complete synthetic inventories and
targeted rejection cases: missing private audit entries, wrong public heads or
origins, hidden nonstandard axioms, missing fresh companions, stale or
substituted outputs, a removed warning gate, duplicate roots, unstable imports,
cached owned artifacts, duplicate JSON keys, path traversal, distinct event and
actual bases, false integration parents, invalid ancestry, changed original
action fields, and changed control bytes. The fixtures are explicitly synthetic
and do not constitute Lean compilation or mathematical acceptance evidence.

The actual failed run `48174366107` remains rejected: it failed during
incremental elaboration and has no fresh owned-root receipts. The separate
checker review also authenticated its archive and confirmed that the internal
build gate rejects its missing strict evidence. Neither a successfully parsed
archive nor a passing checker unit test changes that run's failed status.

## Scope and limits

An accepted report establishes the evidence chain for the designated hosted
execution, using independently retrieved GitHub metadata and the reviewed
unchanged build controls. It does not claim a new local re-elaboration. Borrowed
dependency bodies are absent from this compact packet; their stable recorded
hashes, inherited-source mappings and actual input links are checked.

Mathematical fidelity, nonvacuity, the original action's full contract, and
unchanged prerequisite justification require the separate independent source
reviews. This executable cannot replace those reviews, grant its author
independence for their own Ordinary proofs, or authorize status promotion.
