# Temporary cache warming for one publication PR

**Preparation only. No workflow has been published or run.** The template contains explicit `UNRESOLVED_...` values and refuses to authenticate or restore with those values. Final pins and the rendered workflow require root/build-environment review before execution. This transports dependency progress; it does not grant mathematical acceptance or replace fresh compilation.

## Proposed sequence

1. Complete and independently authenticate the **selection-profile cache exporter**. Its original selected source is `49007d9d917813ecb02bab076f95806765472c1f`; its new exporter run, executed control, artifacts and checkpoint identities are still unknown. Authenticate the small provenance artifact first. Review its exact exporter/source/ABI identities and record the portable ZIP and inner TAR hashes externally; do not obtain trust pins by trusting an unreviewed download's own metadata.
2. Read current main and coordination again. Create a clean owned publication branch from that exact main containing **only** `.github/workflows/trine-publication-warm-6e3577.yml`, and open a draft PR. The branch guard is one exact same-repository branch, for example `codex/publish-trine-equation-20261207-6e3577` or `codex/publish-trine-selection-20261207-6e3577`. No PR number is needed before opening it.
3. Wait for the warming job, cache save and bounded provenance upload to succeed. The checkpoint is downloaded only by the hosted runner. The helper uses current main's unchanged `tools/lean/ci.py restore ... --sha256 ...`, then saves only `.lean-ci/cache` under `lean-v1-<ABI>-publication-warm-6e3577-<run>-<attempt>` in **that PR's** scope.
4. On the same PR, remove the temporary warming workflow and add only the exact accepted single-action proof, one contribution manifest, reviewed evidence and intended metadata changes. The final diff must contain no warming workflow, old validation wrapper or helper workflow. Standard main Lean CI then restores the PR cache through its generic ABI prefix and performs its normal fresh owned-root/audit/Check validation.

Use a separate PR for each action. Breaking follows the selection merge and retains its exact inherited sources. If main advances, refresh the publication baseline and compatibility review; preserve peer changes. Cache reuse remains conditional on matching compiler/configuration ABI, and Lake/standard fresh checks remain responsible for current source validity. No cache deletion, peer ref update, cache-mode override or proof-status change is performed by this helper.

## Observed main: path filters and cache scope

The authenticated observation was main `17d2dbaa48f44af3feefa65c4b9b01af8035faec`. This is a fixed observation, **not a promise of future main freshness**. Exact downloaded snapshots and Git blob identities are in `observed-main.json`.

| Observed source | SHA256 |
| --- | --- |
| `.github/workflows/lean-ci.yml` | `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |

That main workflow's PR filters include `JainFirst/**`, `ci/lean/**`, compiler/configuration files and its own workflow path. They **do not match the new warming workflow path**. A workflow-only initial PR therefore does not start the standard Lean job. The warming helper additionally verifies that the complete branch diff from the pinned base is exactly the addition of that one workflow; it refuses a branch already carrying proof changes.

Checkout retains the full commit graph for these ancestry/diff checks but uses the supported `filter: blob:none` input, avoiding an eager download of unrelated historical branch blobs. Required current checkout/base bytes remain Git-authenticated.

The observed main restores `.lean-ci/cache` using `lean-v1-${{ steps.cache-key.outputs.key }}-`. Its planner discovers a sole added/modified contribution manifest and sets `fresh=true`. Consequently the final one-action proof push fits both cache lookup and fresh-check selection. These conditions must be rechecked if either main file changes. The PR merge-ref cache scope persists across subsequent heads of the same PR; no default-branch cache or cross-PR cache access is assumed.

Sources: [observed main workflow](https://github.com/gexahedron/unit-vector-flows-lean/blob/17d2dbaa48f44af3feefa65c4b9b01af8035faec/.github/workflows/lean-ci.yml), [observed main common driver](https://github.com/gexahedron/unit-vector-flows-lean/blob/17d2dbaa48f44af3feefa65c4b9b01af8035faec/tools/lean/ci.py), and [GitHub cache scope documentation](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching).

## Pinning and rendering

`pins.template.json` names all required pins. `unresolved-pins.json` lists the unresolved fields. They cover the exact publication branch/current main and main CI hashes; completed exporter run/attempt/job/head/event/executed control and script; both artifact IDs, ZIP hashes and sizes; reviewed summary/metadata/TAR hashes and cache size/count; and the successful original selection artifact identity.

The known original selection run/job identifiers identify an intended producer, not a claim that it has completed. Runtime checks require completed runs and successful exact jobs. The actual exporter workflow commit may differ from both its checkout source and PR head; all three are represented separately.

After authenticated review, copy the pin template to a new `pins.final.json`, fill every field, and render:

```sh
python3 -B render_workflow.py \
  --pins pins.final.json \
  --output trine-publication-warm-6e3577.final.yml
```

This command refuses unresolved pins. The existing `.template.yml` was deliberately rendered with `--allow-template`; it is not approved executable control. Review the final YAML hash and all substitutions externally before root adds it at the exact workflow path. The Python control and pin JSON are embedded, so the initial branch needs only the one workflow file. No source under `ci/lean`, `tools/lean`, or a proof prefix needs changing.

## Transport checks

The helper authenticates completed exporter run/job metadata, executed workflow bytes and Git blob, exact portable/provenance artifact metadata and SHA256, and the original selection producer identities preserved by that reviewed exporter. All GitHub requests use read-only repository permissions. Incoming workflow/Python files are treated as data and are never executed.

The small provenance ZIP must contain the exact 15 exporter files, with no extras or duplicates; its own inventory must match every member. The portable ZIP must contain exactly `checkpoint.tar.gz`, `checkpoint.tar.gz.sha256` and `producer-summary.json` at its root. Explicit size bounds, regular-file/type checks, hash checks and the exact names reject traversal, links, duplicate paths and oversized members. No generic ZIP extraction is used. Large downloads are streamed with a pinned byte limit and SHA256, and disk space is checked before the portable download.

The checkpoint's first metadata member must match the reviewed metadata hash, complete compiler/configuration ABI, selected source and actual exporter identities. Its file inventory permits only `cache/<ABI>/...`. The **unchanged main restore** then validates the complete TAR inventory, member types and per-file hashes before changing cache destinations. Its general `runs/` capability cannot apply because the authenticated inventory excludes those paths. Restoration refuses an existing cache and never supplies source files, hooks or fresh run outputs.

After restore, the helper verifies the exact cache inventory and byte count, unchanged checkout/configuration and ABI, then exposes the generic cache key. The save uses the current PR's scope. Final provenance is bounded and uploaded only when its finalization succeeds; large ZIP/TAR files are excluded from that upload. The normal main `fetch` helper is not bypassed or modified: it rejects custom producers, so this workflow explicitly authenticates the download and invokes only the existing checksum/ABI-checked `restore` interface.

## Verification actually performed

The initial `python3 -B -m unittest -v test_warm_control.py` run passed **14 bounded tests**. They exercise unresolved pins, wrong/incomplete producers and artifact identities, source/provenance mismatches, malformed ZIP inventories, path traversal, links, duplicate names, oversized members, summary/sidecar mismatches and cache-only metadata. One integration uses the actual observed main restore function with synthetic compiler identity: a valid cache restores; rogue run members, changed file hashes and symlink TAR members are rejected while the existing cache sentinel remains unchanged. Tests also check embedded source, YAML/shell syntax, main's observed path filter and fresh-manifest/cache-prefix behavior.

A fifteenth focused regression now verifies that an already existing partial download is refused and preserved before any download process starts. That regression and the workflow/embedded-source check were rerun after the final downloader cleanup fix and `blob:none` checkout change. The common restore path and its previous fixture coverage were unchanged.

Build-environment independently reran all 14 tests and checked four real-Git branch fixtures: an exact owned workflow-only draft branch passed; changed base, non-draft PR and an extra proof diff were rejected. This is structural/transport evidence with synthetic producer inputs, not an actual warming execution, Lean run, artifact acceptance or publication. No large checkpoint was downloaded locally.
