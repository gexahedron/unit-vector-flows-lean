# Native blueprint renderer 440d: context-only adaptation review

Status: prepared immutable Git blobs only. No branch/ref update, workflow launch, blueprint mutation, normal blueprint build, Lean execution or proof acceptance has occurred.

## Exact source and candidate bindings

Original files were read at repository commit `1d8a17ec916043f8c7684540c8d99a6339b47725`. The original workflow matches its known Git object, and the computed original helper object was independently fetched back byte-for-byte.

| File | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| Original .github/workflows/continuation-class-blueprint-577a.yml | 1721 | 3b1e95f7ce32d756b46445204bfa7b5fe284680d | c918eb8aad0135e4cddea0290941641f4a5a94962ecc30861c3171904ad9c136 |
| Original blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py | 9273 | 67b20f118b4a5f1e9820eea4e552a3a4831aee16 | 0350dce18969fc8fa13af3ec9a29ab2b99daddf97bb794212245ebd2d57a5f5b |
| Owned .github/workflows/continuation-native-blueprint-440d.yml | 1704 | aaa3f375240159f9dc37df139673fecbd7428692 | 19c43aea1290ef1fa673fed5a1c0fc8e3b847f6fb91901225a0f4cefdbeb6ccb |
| Owned docs/validation/continuation-native-continuity-440d/render-blueprint.py | 9262 | 0ffcff18aa6f2585a6971a4248989b5909974c5f | ecde90cd37334cfde5e01e3f7587b0ded403a7cca59586c6dfa1c5b8bc68b89c |

Both candidate blobs were created with precomputed Git identities and fetched back byte-for-byte. The workflow is not installed on a branch. The intended future branch is `codex/continuation-native-blueprint-440d`.

## Complete ordered replacement list

These are the complete source transformations, applied in listed order separately to each file. Counts were checked in the original transformation state. Reversing the list from last to first reproduces both complete originals byte-for-byte.

| File | Original literal | Replacement literal | Occurrences |
| --- | --- | --- | ---: |
| workflow | `Continuation blueprint render 577a` | `Continuation blueprint render 440d` | 1 |
| workflow | `codex/continuation-class-local-constancy-20261209-577a` | `codex/continuation-native-blueprint-440d` | 1 |
| workflow | `blueprint/evidence/continuation-class-constancy-577a/` | `docs/validation/continuation-native-continuity-440d/` | 4 |
| workflow | `render_blueprint.py` | `render-blueprint.py` | 3 |
| workflow | `continuation-class-blueprint-577a.yml` | `continuation-native-blueprint-440d.yml` | 1 |
| workflow | `continuation-blueprint-render-577a-` | `continuation-blueprint-render-440d-` | 1 |
| workflow | `continuation-blueprint-577a-` | `continuation-blueprint-440d-` | 1 |
| workflow | `.blueprint-render-577a/` | `.blueprint-render-440d/` | 1 |
| helper | `codex/continuation-class-local-constancy-20261209-577a` | `codex/continuation-native-blueprint-440d` | 1 |
| helper | `.github/workflows/continuation-class-blueprint-577a.yml` | `.github/workflows/continuation-native-blueprint-440d.yml` | 1 |
| helper | `JAIN_BLUEPRINT_SUMMARY_577A ` | `JAIN_BLUEPRINT_SUMMARY_440D ` | 1 |
| helper | `continuation-class-blueprint-render-577a/v1` | `continuation-native-blueprint-render-440d/v1` | 1 |
| helper | `continuation-class-blueprint-render-summary-577a/v1` | `continuation-native-blueprint-render-summary-440d/v1` | 1 |
| helper | `.blueprint-render-577a` | `.blueprint-render-440d` | 1 |

The helper now resides in the existing owned docs directory. Accordingly, the workflow's own-packet exclusion moves to that directory and its specific helper is included afterward. The `blueprint/**` trigger and four generated-output exclusions are unchanged. Other files in the owned docs directory do not trigger rendering.

## Preserved controls and behavior

- The repository remains `gexahedron/unit-vector-flows-lean`; the job is an exact owned-branch push with matching repository, event, ref, checkout SHA, workflow SHA and workflow-ref guards.
- Permissions remain `contents: read`. Checkout remains depth 1 with `persist-credentials: false`; there is no token environment, GitHub write operation, Git commit or push.
- Ubuntu 24.04, Python 3.12, the 20-minute timeout, and non-cancelling concurrency policy are unchanged.
- The helper invokes exactly `["python3", "blueprint/build.py"]`. No freeze, relayout, skipped check or builder edit was added. The inspected normal builder is Git blob `ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7` at the original source commit.
- Every tracked non-output file retains its mode, exact Git object and SHA-256 checks before and after rendering. Tracked source changes outside the four outputs are rejected.
- The only output set remains index.html, dependency_graph.svg, archived.html and bundled.html under blueprint/.
- The complete original command log, source-input inventory and manifest accompany the four successful generated outputs. The packet retains actual producer identity and full file hashes.
- Limits remain 16 KiB for the console summary, 16 MiB for each packet file and 24 MiB for the packet. Compression, hidden-file inclusion, retention and missing-artifact behavior are unchanged.
- There is no Lean/toolchain installation, cache operation, proof execution or mathematical-status mutation. The existing explicit rendered-output-only/no-proof-acceptance statement remains unchanged.

Any later placement of this workflow on the named branch can trigger its push event. Activation therefore remains after actual proof acceptance and independent review of the exact metadata source, as directed by the parent task. This preparation performs no activation.

## Executed source checks

Python 3.12.16 successfully parsed the adapted helper with `ast.parse`. Both JavaScript and Python independently applied the complete reverse substitution check, recovering the exact original bytes. Python computed all four SHA-256/Git identities above. No new behavioral test suite or normal blueprint build was run for this context-only change; no YAML-parser execution is claimed.

Exact preparation result:

```json
{
  "context_only_reverse_equality": true,
  "files": {
    "adapted-helper.py": {
      "bytes": 9262,
      "git_blob": "0ffcff18aa6f2585a6971a4248989b5909974c5f",
      "sha256": "ecde90cd37334cfde5e01e3f7587b0ded403a7cca59586c6dfa1c5b8bc68b89c"
    },
    "adapted-workflow.yml": {
      "bytes": 1704,
      "git_blob": "aaa3f375240159f9dc37df139673fecbd7428692",
      "sha256": "19c43aea1290ef1fa673fed5a1c0fc8e3b847f6fb91901225a0f4cefdbeb6ccb"
    },
    "model-helper.py": {
      "bytes": 9273,
      "git_blob": "67b20f118b4a5f1e9820eea4e552a3a4831aee16",
      "sha256": "0350dce18969fc8fa13af3ec9a29ab2b99daddf97bb794212245ebd2d57a5f5b"
    },
    "model-workflow.yml": {
      "bytes": 1721,
      "git_blob": "3b1e95f7ce32d756b46445204bfa7b5fe284680d",
      "sha256": "c918eb8aad0135e4cddea0290941641f4a5a94962ecc30861c3171904ad9c136"
    }
  },
  "helper_python_ast": "PASS",
  "python": "3.12.16"
}
```

## Complete source delta

```diff
--- original/workflow
+++ owned/workflow
@@ -1,23 +1,23 @@
-name: Continuation blueprint render 577a
+name: Continuation blueprint render 440d
 
 on:
   push:
-    branches: [codex/continuation-class-local-constancy-20261209-577a]
+    branches: [codex/continuation-native-blueprint-440d]
     paths:
       - 'blueprint/**'
-      - '!blueprint/evidence/continuation-class-constancy-577a/**'
+      - '!docs/validation/continuation-native-continuity-440d/**'
       - '!blueprint/index.html'
       - '!blueprint/dependency_graph.svg'
       - '!blueprint/archived.html'
       - '!blueprint/bundled.html'
-      - 'blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py'
-      - '.github/workflows/continuation-class-blueprint-577a.yml'
+      - 'docs/validation/continuation-native-continuity-440d/render-blueprint.py'
+      - '.github/workflows/continuation-native-blueprint-440d.yml'
 
 permissions:
   contents: read
 
 concurrency:
-  group: continuation-blueprint-render-577a-${{ github.ref }}
+  group: continuation-blueprint-render-440d-${{ github.ref }}
   cancel-in-progress: false
 
 jobs:
@@ -33,16 +33,16 @@
         with:
           python-version: '3.12'
       - name: Check the scoped renderer helper syntax
-        run: python3 -m py_compile blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py
+        run: python3 -m py_compile docs/validation/continuation-native-continuity-440d/render-blueprint.py
       - name: Run the unchanged normal builder and emit source-bound outputs
         id: render
-        run: python3 blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py
+        run: python3 docs/validation/continuation-native-continuity-440d/render-blueprint.py
       - name: Preserve the complete render packet
         if: always() && steps.render.outcome != 'skipped'
         uses: actions/upload-artifact@v4
         with:
-          name: continuation-blueprint-577a-${{ github.run_id }}-${{ github.run_attempt }}
-          path: .blueprint-render-577a/
+          name: continuation-blueprint-440d-${{ github.run_id }}-${{ github.run_attempt }}
+          path: .blueprint-render-440d/
           include-hidden-files: true
           compression-level: 6
           retention-days: 30
--- original/helper
+++ owned/helper
@@ -17,19 +17,19 @@
 import time
 
 REPOSITORY = "gexahedron/unit-vector-flows-lean"
-BRANCH = "codex/continuation-class-local-constancy-20261209-577a"
-WORKFLOW = ".github/workflows/continuation-class-blueprint-577a.yml"
+BRANCH = "codex/continuation-native-blueprint-440d"
+WORKFLOW = ".github/workflows/continuation-native-blueprint-440d.yml"
 OUTPUTS = (
     "blueprint/index.html",
     "blueprint/dependency_graph.svg",
     "blueprint/archived.html",
     "blueprint/bundled.html",
 )
-SUMMARY_PREFIX = "JAIN_BLUEPRINT_SUMMARY_577A "
+SUMMARY_PREFIX = "JAIN_BLUEPRINT_SUMMARY_440D "
 MAX_SUMMARY_BYTES = 16 * 1024
 MAX_FILE_BYTES = 16 * 1024**2
 MAX_PACKET_BYTES = 24 * 1024**2
-SCHEMA = "continuation-class-blueprint-render-577a/v1"
+SCHEMA = "continuation-native-blueprint-render-440d/v1"
 
 
 def encoded(value) -> bytes:
@@ -116,7 +116,7 @@
         "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME",
         "GITHUB_REF", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF")}
     summary = {
-        "kind": "summary", "schema": "continuation-class-blueprint-render-summary-577a/v1",
+        "kind": "summary", "schema": "continuation-native-blueprint-render-summary-440d/v1",
         "packet_schema": SCHEMA, "source_commit": source, "producer": producer,
         "transport": "complete-original-files-in-actions-artifact",
         "file_count": len(records), "total_raw_bytes": total, "files": records,
@@ -132,7 +132,7 @@
     repo = Path.cwd().resolve()
     source = git(repo, "rev-parse", "HEAD").decode().strip()
     source_guard(repo, source)
-    packet = repo / ".blueprint-render-577a"
+    packet = repo / ".blueprint-render-440d"
     packet.mkdir(exist_ok=False)
     log = packet / "command.log"
     before_outputs = {name: file_record(repo / name) for name in OUTPUTS}
```

All executable control flow, file hashing, provenance guards, output restrictions, limits and permissions outside the listed repository-context substitutions are byte-for-byte unchanged. Source metadata, original action records and all frozen layout inputs remain untouched.
