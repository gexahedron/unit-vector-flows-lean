# Independent review: native limit evidence receiver v2

Reviewer: `/root/paper_audit`  
Date: 2026-12-09  
Repository: `gexahedron/unit-vector-flows-lean`  
Review kind: exact immutable-source and integration review; no local execution

## Inspected immutable identities

- Receiver draft commit: `99d02266b8e47295f5d50b61ccb5f81d66a06d52`.
- Receiver draft tree: `67ed168fe1e911096fa7befdb1c258c9d26db56d`.
- Receiver workflow: `.github/workflows/native-limit-evidence-review-ba51.yml`, Git blob `5de35dc7583e60fa643bec3ca63b008825699e1c`.
- Previously reviewed v1 workflow: Git blob `a2a4ac7182646ef7a093a0133c8a07f79ba67e50` at draft `dea04ec1711a1baccf3817d5d55cb4f81632192d`.
- Unchanged evidence checker: `tools/lean/verify_native_limit_evidence_ba51.py`, Git blob `79717635a650a9ec9347be5f6e57d5c3c415975e`, pinned SHA-256 `1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524`.
- Authoritative namespace producer: `tools/lean/ci.py` at proof `a6fee6e66ff575bc5806bc5a2f221bd3ae9ebfc3`, Git blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`.

The reviewer independently fetched the workflow, checker, producer source and draft Git commit. The tree identity above was read from the immutable Git commit object. Full decoded checker contents are byte-identical to the previously reviewed checker.

The original receiver review remains applicable: immutable Git blob [5d6de9f934f237ecae694f05088dc516c84de2a9](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs/5d6de9f934f237ecae694f05088dc516c84de2a9).

## Complete substantive v2 delta

V2 makes two additions to the final recording step and adds the new inventory file to artifact upload:

1. It checks the original provider ZIP's 64 MiB log-transfer limit before writing `authenticated-acceptance.json` or printing `NATIVE_LIMIT_AUTHENTICATED_ACCEPTANCE`.
2. It builds `compiled-source-sha256.json` from authenticated strict-inherited project outputs, the 28 implementation roots and one Audit root, and the three configuration files. It records the inventory count and SHA-256 in authenticated acceptance and emits sorted `NATIVE_LIMIT_COMPILED_SOURCE` JSON rows.

The provider authentication, untouched ZIP digest and size checks, bounded extraction, exact proof commit/tree checkout, every-tracked-source comparison, reviewed checker invocation, compiler and package identity checks, fresh-owned-output checks, exhaustive axiom checks and read-only GitHub permissions are unchanged.

## Producer semantics and inventory coverage

The independently inspected `fresh_project_namespace` implementation establishes:

- `built = repo / ".lake/build/lib/lean"`.
- Candidate borrowed outputs come only from the `JainFirst` subtree and `JainFirst.*` files in that project build directory.
- Every owned output basename and companion facet is excluded.
- Each borrowed record retains `"source": str(source)` using the original project build path. Resolving a filesystem link is confined to the hard-link operation and does not change the recorded source string.
- External package namespaces remain separate Lean-path entries; they are not mixed into this borrowed project-output map.
- The producer records and subsequently verifies the borrowed source/target digests are unchanged.

Consequently, filtering borrowed records by the exact `.olean` suffix and removing the literal `/.lake/build/lib/lean/` prefix maps those records to the appropriate tracked project `.lean` paths. The receiver fails closed if the expected marker or tracked source is absent. Other facets of the same module do not introduce separate source files.

The inventory is **conservative**: it includes all borrowed project modules in the fresh namespace, not only the smallest set of modules actually imported by the contribution. This is safe for later integration comparison. It may require re-verification when an unrelated-but-borrowed module changes, but does not understate the project source set supplied to the namespace.

Every derived source must be in `binding["source_sha256_before"]`. Owned sources and `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` are added from the same authenticated map. Before this step, the receiver verifies that map against every tracked file in the exact proof checkout; the unchanged checker verifies the before/after source maps agree and authenticates the complete strict result.

External package source identity continues to be established by the unchanged compiler/package checks and pinned lock file. The new project-source inventory does not purport to replace those checks or contain external package source files.

## Integration use and acceptance boundaries

The new file, sorted JSON rows, inventory SHA-256 and entry count provide an exact, reproducible project-source set for comparing a later integration checkout with the compiled proof. Such a comparison should validate the complete inventory and configuration entries, preserving the original producer/checker evidence. The inventory is evidence of source identity; it is not itself a new compiler run, source review or merge authorization.

The unchanged checker runs before this final recording step and can produce its independent primary-check result even if the transfer-size check later fails. However, an oversized archive can no longer produce this step's authenticated-acceptance file or marker. A successful primary check and a complete permanent transfer remain distinguishable outcomes.

The bounded transfer still emits 192 KiB raw parts, each split into 8192-character base64 lines, followed by the part inventory. Permanent publication must verify the final part inventory, every part length/digest, total size and complete provider ZIP SHA-256. An acceptance marker alone does not establish that all subsequent transfer lines were received. The uploaded untouched original archive remains a separate recovery path.

The final receiver retains placeholder proof, controller, run, job and artifact identities. Concrete substitutions must be reviewed against the actual successful producer before publication or execution. No successful primary run is presumed by this template review.

## YAML representation check

A reported inline `run: |          python3` anomaly was a tool-display/reconstruction discrepancy, not an actual change in either inspected Git blob. In exact v2 content, workflow line 125 is `        run: |` and the next line begins the indented Python command. All four `run: |` blocks have literal newlines after the YAML block indicator. The v1 blob has the same correct block boundaries. No v3 repair was necessary or reviewed.

The offline workspace prevents an independent local YAML parser, shell parser or Python execution. This report does not claim such execution. The review inspected the exact source and complete v1-to-v2 diff; the unchanged checker is still authenticated by its original reviewed bytes and pinned digest.

## Result

No blocker was found in the v2 delta. The earlier acceptance-ordering concern is resolved, and the conservative compiled-source inventory is useful for source-preserving integration without weakening any existing evidence gate.

This is source review only. Actual fresh compilation, exhaustive origin/axiom evidence, final concrete producer pins, complete artifact transfer and independent mathematical-contract review remain required. The reviewer creates only this immutable report blob and moves no repository refs.
