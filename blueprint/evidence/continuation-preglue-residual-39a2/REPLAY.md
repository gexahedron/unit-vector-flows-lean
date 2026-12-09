# Replay of the original accepted build evidence

The accepted proof is `f02f13163d0743de61a7ad85c40cfc55db97dc4c`, checked by
controller `399abc9d6dca5c268b15f92975cb2b77b5c3da51` in
[run 48248844443](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48248844443),
attempt 1, job `148113938160`.

## Preserve and reconstruct the exact provider ZIP

`raw/artifact-parts.json` records artifact `16258454438`, its 11,710,249 bytes,
and provider SHA-256
`99c216b746d6330488417c00e2e4b48080676b5dae0c9d28c9b40a31ff463a9d`.
The adjacent fifteen files are consecutive raw binary pieces of that exact
ZIP. No ZIP member was changed and the archive was not repacked. The manifest
records each piece's offset, length, SHA-256 and Git blob identity.

From the repository root, choose a new destination and run:

```bash
python3 blueprint/evidence/continuation-preglue-residual-39a2/reconstruct-original-artifact.py \
  --output /tmp/continuation-residual-39a2-original.zip
```

The helper verifies every part and the whole ZIP before opening the output;
it refuses to overwrite an existing destination. It holds approximately
twice the ZIP size in memory. An interrupted write may leave an incomplete
output; use a different new destination for a retry. The independent verifier
below rejects any incomplete or altered ZIP.

## Recheck the preserved evidence

The exact proof and controller Git objects must be available locally. A
standard full clone fetching all branches includes them; partial clones may
need to fetch the cited proof/controller branches and the review baseline
`804bd3bfcb4e96560a10115512de775ca4e94565`.

```bash
python3 blueprint/evidence/continuation-preglue-residual-39a2/verify-original-evidence.py \
  --archive /tmp/continuation-residual-39a2-original.zip \
  --provider-artifacts blueprint/evidence/continuation-preglue-residual-39a2/accepted/provider-artifacts.json \
  --artifact-id 16258454438 \
  --provider-run blueprint/evidence/continuation-preglue-residual-39a2/accepted/provider-run.json \
  --provider-jobs blueprint/evidence/continuation-preglue-residual-39a2/accepted/provider-jobs.json \
  --proof f02f13163d0743de61a7ad85c40cfc55db97dc4c \
  --controller 399abc9d6dca5c268b15f92975cb2b77b5c3da51 \
  --repo . \
  --run-id 48248844443 --attempt 1 \
  --output /tmp/continuation-residual-39a2-review.json
```

Use a new report path. The verifier reads the ZIP directly and never rewrites
its evidence. It checks all 120 inventoried inner files, exact committed
sources and controls, provider/run/controller binding, the 3,084-module native
source closure, all qualified borrowed records, all twelve fresh compiler
receipts and seventy-two companions, every required public type and contract
body, all actual-origin rows and all recursive standard-three axiom counts.

This replay rechecks the preserved run against the committed authenticated
provider metadata. The independent referee also corroborated that metadata
through separate live authenticated provider requests before acceptance.
The script does not invoke Lean again or download a new dependency cache.
Borrowed dependency binary bodies are qualified by the pinned original
native no-build and stability receipts and are intentionally absent from the
scoped packet. Fresh owned binary bodies are all present. A new compilation
uses the repository's normal `docs/build-cache.md` procedure and this
contribution's twelve-root manifest.

## Read the mathematical and executable evidence

- `independent-final-review.md`: the separate mathematical acceptance after
  reading all 58 full types and all five contract bodies against the original
  action, inherited interfaces and manuscript.
- `independent-final-evidence.json`: the verifier's original successful result.
- `accepted/Audit.log`: an unchanged copy of the complete original audit log.
- `accepted/strict-results.json`: the unchanged original twelve-root receipts.
- `accepted/original-manifest.json`: the unchanged complete inner inventory.
- `accepted/audit-summary.json`: a convenient derived count summary, explicitly
  linked to the original audit log digest.
- `original-action.json`: the original action statement and assumptions.

The receipt's original wording correctly requires independent review. That
review is supplied separately; the original receipts and logs are not edited
to announce acceptance. Earlier diagnostic directories are historical failed
attempts and contribute no missing success receipt to this accepted run.
