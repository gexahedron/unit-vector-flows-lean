# Compact-escape build baseline: bounded read-only preflight

**Feasible for bounded local diagnostic iteration after the parent-owned package seed completes and the two canonical source headers are verified. The compatible nonowned project baseline is EMPTY. No build, provision apply, cache copy, Git mutation or artifact download was performed by this reviewer.** Existing outputs and a diagnostic seed do not establish qualified imported-artifact lineage or mathematical acceptance.

Reviewer `/root/build_basis`; target branch moves were performed by the parent. Both actual main and isolated target were at `61607d9d81dc6be81a988d753e797a2e6d5eaa59` when the dry plan completed. Source producer: `/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1`; target: `/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean`. Read `docs/build-cache.md`, `provision.py`, `local_ci.py` and the relevant pinned `ci.py` planning/identity/fresh-check code. No models or subagents were consulted.

## Exact two-root scope

The proposed one-action manifest is `ci/lean/contributions/compact-escape-20261210.json`, naming action `generic-topology--escape-from-unique-limits`, implementation `JainFirst.Analysis.CompactEscape` and audit `JainFirst.Analysis.CompactEscapeAudit`. The actual proposed implementation header imports exactly `Mathlib.Topology.Sequences` and `Mathlib.Algebra.Order.Archimedean.Real.Basic`. The actual proposed audit header imports the same owned implementation (public and import-all readings) and external `Lean`. It imports no additional Jain or TauCeti source.

The explicit nonowned Jain/TauCeti dependency list is `[]`. This is the compatible nonowned-project baseline; no project output needs to be seeded or borrowed. The two owned roots must still be freshly checked in implementation-before-audit order, and the audit must actually consume the fresh implementation output. The headers checked here are the proposed packet's files. **Canonical-path header verification remains pending until the parent installs those exact roots.** Reconfirm the same import closure if either header changes.

A comment/string-aware textual transitive import preflight, explicitly adding the audit's `Lean` umbrella and the implicit `Init` input, found **3,621 external source modules**: 2,419 toolchain modules; 909 Mathlib; 74 Batteries; 38 importGraph; 14 Qq; 132 Aesop; 13 ProofWidgets; 4 LeanSearchClient; 13 Plausible; and 5 toolchain Lake modules. No source was unresolved, and no nonowned Jain or TauCeti module appeared. This expands the old implementation-only 2,693-module inventory; every one of those old source hashes matched current actual main. All 3,621 current expected `.olean` paths were present, diagnostically. This is textual feasibility, not Lean's parser, Lake recipe admission, output currentness or provenance qualification. No compiled-output hashes or runtime cache content were changed.

## Default provision plan: passed, not applied by this reviewer

The exact read-only command executed was:

```sh
python3 tools/lean/provision.py \
  --source /Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1 \
  --repo /Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean
```

No `--apply`, `--include-project` or `--producer-idle` flag was supplied. It returned `status=plan`, no refusal, `project_build_included=false`, `project_source_sha256=null`, and `producer_idle_acknowledged=false`. The selected payload is **all ten locked package repositories only**, including their warm builds and self-contained Git metadata: TauCeti, Mathlib, Plausible, LeanSearchClient, importGraph, ProofWidgets, Aesop, Qq, Batteries and Cli. It inventories **234,180 regular files**. TauCeti is included by the package-only provisioner's whole-lock policy even though this contribution does not import it. No project `.lake/build` output is selected.

The tool checked identical source/target compiler, platform, architecture, toolchain/manifest/Lake configuration hashes, exact locked package HEADs and package cleanliness. It accepted the destination as fresh with no `.lake` at planning time, local regular producer package paths, independent package Git metadata, supported relative-file-link policy and no unsupported tree entries. The provisioner will recheck changing producers during an actual apply, refuse mutable sharing/hardlink or ordinary-copy fallback, and require explicit idle-owner acknowledgement.

Exact ABI key: `ce79685e4af9ddbb09dc3cfe832886b1`. Platform `Darwin`, architecture `arm64`; Lean `4.36.0` release (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`); compiler SHA256 `a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e`; Lake `5.0.0-src+611c117`. The configuration hashes match actual main and target exactly:

- `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lake-manifest.json`: `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10`
- `lakefile.toml`: `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d`

The exact measured planning cost is metadata inventory of those 234,180 files, package/compiler/configuration validation and harmless compiler/Lake identity probes. No apply/clone timing, private APFS allocation or promised disk cost was measured, and apparent tree bytes must not be interpreted as unique physical allocation. The parent subsequently elected and coordinated a strict APFS packages-only apply, with both workspace owners idle and a reported 25 GiB free; that apply and its receipt are parent-owned and are **not claimed executed or verified here**. On the parent's instruction, this reviewer stopped compiler/version probes and cache access before that operation.

## Process and worker coordination

A commands-only global process snapshot recorded PIDs/PPIDs and executable names, never arguments or credentials. One transient `lean` process appeared concurrently with the provisioner's own identity probes. A second approved global snapshot **after the dry plan completed showed zero Lean/Lake processes**. This is an observation at one time, not permission to assume an idle producer later. The parent explicitly coordinated the package apply and instructed all agents to remain idle; no further runtime probes were made after that instruction.

The future budget is **one Lean process, one Lean thread, 10,000 MiB per process**, across every caller. `local_ci.py`/the common gate supports this budget; manual native compilers bypass shared worker slots and must not run concurrently. Resource limits do not establish proof-option or import-lineage equivalence. No worker was started by this preflight.

## Linux checkpoint: metadata authenticated, archive untouched

Read-only GitHub connector metadata and the exact REST attempt-1 metadata confirm [Lean CI run 48480698927, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48480698927), successful main `push`, source `bb6957099011e07b7776e223e38c2c3403485c2c`, workflow `.github/workflows/lean-ci.yml`; successful job `148933227313`. The checkpoint artifact is ID `16371348243`, name `lean-checkpoint-1`, available and unexpired at inspection, **1,651,028,286 bytes**. Its API **ZIP** digest is `e10082869bb6bba01cfa1ce2fd82ee9caf000a4452af82a016fdada472be6bf7`. The parent-mentioned `423bef…` checksum is not this API ZIP digest; it may identify the inner checkpoint. That inner checksum/content was not downloaded, opened or independently verified here. Do not equate transport and inner-archive roles.

Local immutable Git blobs prove that `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, `tools/lean/ci.py`, `tools/lean/lean_gate.py` and `.github/workflows/lean-ci.yml` are byte-identical between that Linux producer source and current main. This establishes compatible **source/config/controller pins**, not the archive's actual Linux compiler ABI, restored file inventory or complete recipe/input chain. The run is a default trusted main-push producer for the unchanged common fetch guard; no arbitrary-PR exception is required. Its compiled Linux bytes must never be adopted into the native Mac cache.

For a later Linux use, the common fetch/restore must still authenticate the exact run/attempt/artifact, verify the inner archive checksum and full safe-path/file inventory, and enforce the Linux ABI. Mathematical acceptance requires current fresh owned checks and the exhaustive actual-origin/axiom audit plus independent contract/evidence review. No old checkpoint receipt is translated or treated as acceptance for these new roots.

## Bounded next commands and remaining acceptance gap

After the parent's seed-completion signal and exact canonical implementation/audit/manifest header check, select **only the named contribution**:

```sh
python3 tools/lean/local_ci.py plan \
  --contribution ci/lean/contributions/compact-escape-20261210.json
```

Inspect `.lean-ci/plan.json`: exactly the two named roots, the single audit, the intended action and `whole_project=false`. Using this explicit contribution avoids accidental umbrella/all-project planning or unrelated topic-diff expansion. This preflight did not invoke that plan because the canonical root files were not yet installed and the parent was provisioning.

Before allowing dependency compilers, a parent-approved cache-only Lake recipe check of the two direct external Mathlib module targets can distinguish complete current external recipes from mere `.olean` presence. Stop on any missing recipe/input and report it, rather than silently permitting a cold external rebuild. Toolchain `Lean`/`Init` inputs are distribution outputs, separately bound by the exact installed compiler/toolchain and fresh import receipts. Do not use `lake --old` or invent traces.

The bounded common fresh command, when separately authorized and the external basis is ready, is:

```sh
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json \
  --fresh --jobs 1 --memory-mib 10000
```

The wrapper keeps plans/logs/strict outputs private and selects the shared artifact cache. The unchanged fresh checker uses `warningAsError=true`, one Lean thread and the stated cap. Implementation and audit remain new owned roots; their fresh receipts, all output companions, fresh-import binding, exhaustive public/private/generated declaration coverage and recursive axioms still need actual inspection. Warm native external outputs have availability but no qualified lineage established by this preflight; local seed success does not remove that gap.

Normal Linux CI is also a bounded option here: the manifest targets two owned roots and there are **zero inherited project modules**, so no large Jain dependency rebuild is necessary. It already obtains locked sources/official Mathlib cache and performs common fresh checks. Its default official-cache acquisition can transfer a much broader external payload than the 909 Mathlib source modules needed here; it is not automatically cheaper than the chosen one-time CoW package seed. The 1.65 GB historical full checkpoint is optional acceleration, not a required project baseline for this action. A missing official/current external cache must be reported before a cold build. No CI job was started or cancelled here.

All report data are feasibility/provenance only. No theorem, axiom audit, source-only draft, inherited output or blueprint action is promoted by this preflight.
