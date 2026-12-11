# Hosted recovery path review after executor replacement

This is a read-only infrastructure review, not compiler or mathematical
acceptance. No new workflow or audit implementation was changed by this reviewer.

## Existing common workflow

The recovered repository at the published branch contains
`.github/workflows/lean-ci.yml`. It already supports pull requests changing
`JainFirst/**` or `ci/lean/**`, and `workflow_dispatch` with a `contribution`
input. On a pull request, it computes the merge base and discovers a single
changed contribution manifest. With that manifest, it requests fresh checks.

For this lane the explicit manifest is
`ci/lean/contributions/continuation-breaking-value-uniqueness-573d.json`.
The workflow computes the common compatible cache key, restores
`.lean-ci/cache` from the `lean-v1-<key>-` prefix, restores the locked package
sources and official mathlib cache, and invokes unchanged `tools/lean/ci.py`
with `build --plan .lean-ci/plan.json --fresh --jobs 1 --memory-mib 10000`.
It saves incremental progress and publishes the complete portable checkpoint
and logs even after a build failure. This gives a durable route to fresh
checks without relying on the vanished executor directories.

This common workflow is already present; opening/updating the contribution's
pull request can trigger it. A dispatched run can name the manifest explicitly.
Its real plan must still be inspected to confirm the exact five owned roots.
Any hosted evidence verifier must accommodate the real common receipt layout
and its recorded resource flag rather than pretending it used the earlier
local `-M4096` plan. This does not alter proof trust or permit cached owned roots.

## Verified existing donor metadata

GitHub's connected API was queried after the host replacement. It reported:

| Item | Observed value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Donor source commit | `8dff0128950400292d98f16e584be93e058ac31e` |
| Donor run | `48169698680` |
| Workflow name / status / conclusion | `Lean CI` / `completed` / `success` |
| Artifact | `16223281123`, `lean-checkpoint-1` |
| Artifact bytes | `3599096777` |
| Artifact ZIP SHA-256 | `c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f` |
| Artifact expired | `false` |
| Artifact expiry | `2026-12-22T22:02:15Z` |
| Artifact head branch | `main` |

Provider endpoints used:

- `https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/runs/48169698680`
- `https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/artifacts/16223281123`

The API query for push runs at initial main
`3743428f6731f92240cbec759b8eb67904d9543e` returned no runs. No assumption of
an accepted current-main native build is justified by that query.

The existing workflows `continuation-finite-energy-check-4210.yml` and
`native-interior-scoped-check-d032.yml` show a stronger fallback for an
incremental-cache miss: authenticate this exact run/attempt/artifact identity,
check the outer ZIP size and digest, verify the bounded ZIP inventory,
authenticate the inner checkpoint and producer marker, then invoke the
unchanged common checkpoint restorer. They verify the compiler/configuration
ABI key `46bc52e7df9951794fac271d46a5013a`. Restored bytes are dependency cache
only; every owned root must be checked freshly. The cache-recovery agent
independently confirmed that its preserved 39a2 provenance points to this
same native donor.

No multi-gigabyte artifact was downloaded by this reviewer. Actual restoration,
source qualification, final fresh compilation, complete audit transcript review
and resulting artifact integrity verification remain required. If the generic
cache restore has inadequate coverage, adapting the already documented pinned
fallback is preferable to treating an arbitrary newer cache as accepted evidence.
