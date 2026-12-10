# Read-only hosted validation fallback findings

Observed 9 December 2026. This is an integration/compute scout, not mathematical
acceptance. The scout performs read-only remote inspection. After a local
isolation setup exited with status 137 amid memory pressure, the parent launched the
backup described below. No archive was downloaded or peer artifact republished
by this scout. Primary proof PR #190 remains separate from the validation PR.

## Hosted backup launched

The parent created source-identical child
`81813f3ac8e508a9a56ffdab97237cec4ae86643` of the validation checkpoint, without
the skip-CI marker. Its source tree remains
`a3088ffbf0e78b4c7674a8f3c141d68a4a60271a`.
[Validation PR #196](https://github.com/gexahedron/unit-vector-flows-lean/pull/196)
is **draft, DO NOT MERGE**. It is a compute-only source composition, not an
upstream acceptance or replacement for primary PR #190.

| Observation | Value |
| --- | --- |
| Validation branch | `codex/continuation-native-continuity-validation-440d` |
| PR head | `81813f3ac8e508a9a56ffdab97237cec4ae86643` |
| PR base at launch | `85955ce94fe9b1d76f637cc34a1f1a47f97a4cd2` |
| GitHub prospective merge | `f83ecb3e493711f5cbf6183faeff06ae2ea67124` |
| Mergeability observation | `true`; draft and unmerged |
| Hosted run | [48425469848, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48425469848) |
| Event / created | `pull_request`, `2026-12-09T22:56:33Z` |
| Initial run status | `queued` |
| Actual checked integration and plan | Pending job checkout/planner; expected 65 roots |
| Cache hit / failing root | Not yet observed |

The prospective merge ID is not yet asserted to be the actual compiler input;
the checkout and planner must establish that. Queue or mergeability status is
not compiler evidence. This validation PR must never be merged.

## Why PR #190 has no checks

The repository's [Lean CI workflow](https://github.com/gexahedron/unit-vector-flows-lean/blob/a288d3696904c763b280d842895a7d1d955650ad/.github/workflows/lean-ci.yml)
is active (workflow ID `444060126`). API queries returned zero runs for
`d66911d240fa17ae910f449fdb7a54b0c1396c82` and
`c4920b55e77dfefec66aa2c6abf610ab03443f6a`, and zero `pull_request` runs for
`codex/paper-gap-20261209-440d`.

Both commits have `[skip ci]` in their messages. So does validation commit
`400b278e117ad0536615737c1e2e3cf2d386ec48`, which likewise has zero runs.
[GitHub documents](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/skip-workflow-runs)
that this marker suppresses `push` and `pull_request` workflows, including when
present in a pull request's HEAD commit. Simply opening a validation PR at
`400b278e...` would therefore still skip the automatic workflow.

A source-identical validation child without the skip marker can
trigger the existing workflow through a clearly labelled **DO NOT MERGE** draft
PR, as the parent subsequently did for #196. The existing
`workflow_dispatch` route is unaffected by the skip marker, but manual-event
checks need not satisfy a PR's required-check policy; see
[GitHub's required-check guidance](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/troubleshooting-required-status-checks).

## Hosted build scope

The default workflow discovers exactly one added contribution manifest, but its
planner also includes every changed Lean source. A normal validation-source PR
against main therefore requests **65 fresh roots**: our eight plus the 57
validation-only predecessor sources. Its explicit audit list comes from our
manifest, while the changed predecessor `Audit.lean` is itself a requested root.
The scoped no-base contribution plan used by our reproduction recipe requests
only the eight owned roots and builds imported dependencies as needed.

Neither path permits merging the validation branch. The primary proof checkpoint
is [d66911d](https://github.com/gexahedron/unit-vector-flows-lean/commit/d66911d240fa17ae910f449fdb7a54b0c1396c82);
the complete validation source union is
[400b278](https://github.com/gexahedron/unit-vector-flows-lean/commit/400b278e117ad0536615737c1e2e3cf2d386ec48).

## Available cache and checkpoint candidates

| Producer | Observed result and available artifact | Scope caveat |
| --- | --- | --- |
| [PR #134 run 48302958398, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48302958398) | Success at checked integration `6f8e253b4d31f85943402b7810f9375e7a2dea9f`, proof head `ce64be11f681e2d7f4a14d503af8c8fc723df174`; restored about 3.09 GB of incremental cache | Its saved cache belongs to the PR merge ref. The only uploaded artifact is the separately gated 29,499,366-byte scoped raw evidence packet, ID `16288050965`, not a full dependency checkpoint. It was neither downloaded nor republished. |
| [Full main baseline run 48169698680, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48169698680) | Success at `8dff0128950400292d98f16e584be93e058ac31e`; artifact `16223281123`, `lean-checkpoint-1`, **3,599,096,777 bytes**, unexpired until 22 December 2026 | This is the explicit full-checkpoint fallback already used by the reviewed predecessor controller. A future consumer must verify the artifact and invoke the unchanged common restorer. |
| [Recent main run 48383475550, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48383475550) | Success at `670a632339b34bcb1924757adf8be406fc711fb1`; artifact `16326687677`, `lean-checkpoint-1`, **2,154,517,178 bytes**, unexpired until 23 December 2026 | Its log shows a roughly 1.85 GB default-main cache hit. Its smaller size does not establish coverage of the full 3,151-module project cone. |

Both the full main baseline and recent main candidate have exactly the same
`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `tools/lean/ci.py` and
`tools/lean/lean_gate.py` Git blobs as our primary proof checkpoint. Their
observed Linux cache ABI key is `46bc52e7df9951794fac271d46a5013a`. These are
compatible candidates for acceleration; this scout does not qualify every
binary/source/import relationship or grant proof acceptance.

The predecessor's [exact fallback controller](https://github.com/gexahedron/unit-vector-flows-lean/blob/ce64be11f681e2d7f4a14d503af8c8fc723df174/.github/workflows/continuation-equation-continuity-check-830f.yml)
pins full-baseline artifact `16223281123` by both its exact byte count and ZIP
SHA-256:

`c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`

It accepts exactly the two ZIP members `checkpoint.tar.gz` and
`checkpoint.sha256`, then uses the unchanged common `ci.py restore` with the
authenticated inner digest. A future fallback can consume that existing main
checkpoint without publishing or copying the predecessor's separately gated raw
evidence packet.

## Cache visibility and duration limits

The predecessor run saved this cache key:

`lean-v1-46bc52e7df9951794fac271d46a5013a-continuation-equation-830f-full-48169698680-1-6f8e253b4d31f85943402b7810f9375e7a2dea9f-1`

Its earlier restore hit the same prefix ending in
`ac93213c5b7d26f5fe93824ce5fd8b7458d60406-1`. A new sibling PR cannot assume
access to these caches: [GitHub scopes PR-generated caches to that PR's merge
ref](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching).
Default-main caches are visible, but their actual coverage must be checked.
The connector does not expose the repository cache-list endpoint, so this
scout verified observed restore/save keys from job logs rather than claiming a
complete live cache inventory.

The successful predecessor job took **35 minutes 40 seconds**. Its combined
incremental/fresh step took **30 minutes 51 seconds**; the warm incremental
portion took approximately **2 minutes 45 seconds**, followed by about
**28 minutes** for all 57 fresh roots. These are measurements of that exact
warm run, not a forecast for an unseeded validation PR.

With the verified full baseline explicitly restored, a hosted 65-root check
would plausibly take roughly **45–90 minutes**, allowing for rebuilding missing
predecessor outputs, our additional roots, and checkpoint transfer. This is an
estimate, not an established bound. Relying only on the smaller latest-main
cache could expose a much larger cold dependency rebuild; no short duration is
claimed for that route. Queue delay is additional.

The local chain has already qualified the required dependency cone and
refreshed some affected descendants. The later local-isolation exit 137 and
observed memory pressure motivated the larger hosted backup. Final fresh roots, executed-audit
review, dependency join, evidence acceptance, and upstream owner integration
remain required regardless of where a build runs.
