# Author-independent review: isolated codec diagnostic

Verdict: approved for the proposed isolated diagnostic execution at the exact commit below. This is source/workflow approval only. No diagnostic has been run by this referee, no project proof is accepted, and the active proof branch remains a separate acceptance path.

## Immutable candidate

Candidate commit: `7d2fa901e3d608b55364cdc2ccc2cab2d60dc124`.
Tree: `d8690628d81e1a4c79556194277c5f68f5b69180`.
Sole parent: review checkpoint `ae56192dba395f481f352f3228ca057ec9dc7f05`.

I independently fetched the commit and comparison against its parent. The single commit adds exactly six files: the dedicated workflow plus CodecCheck.lean, FrozenAuditV1.lean, source-manifest.json, verify_codec_diagnostic.py and README.md under the owned codec-check documentation directory. There are no modifications or deletions of existing files. I computed Git blob IDs and SHA256 hashes from the reviewed local UTF-8 bytes and matched all five executable/source/manifest entries to the immutable comparison; I read the sixth README directly at the candidate commit.

| File | Git blob | SHA256 |
| --- | --- | --- |
| Workflow | `1a57b3a6237882ccdc3ca8ff7c43ccfcdb0c0fc7` | `bb18027a4a6b55c61a13be102a979dd0b46a40a92ff0441d0ea7f8ac3fe57ca4` |
| Driver | `62e8af9d7632367cb8fcdeb2fc93dbd1d922bb31` | `78e1c399f5a5a25a232fb551a96d1478f2b4d74c411f94d44a28d042fb3b90c6` |
| CodecCheck.lean | `4a5877469eef9b5ee8c75b5c1c93d1fc02d3c012` | `4e6d88dc1af753f0cd62fd8a35b61a27ba94170fa8728977575799324992d296` |
| FrozenAuditV1.lean | `a6d6131dc3a202e48b08ffbe59781f7e6468e320` | `5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f` |
| source-manifest.json | `6f52dede6b5e28b38a940b21ba8f22f643be5e15` | `fdd165aa3021d17e59661932499a58b966b2cd6da4c731357d6aef6d9e2842a7` |

## Isolation and provenance

The workflow triggers only a push on `codex/relative-universal-codec-check-f0de` affecting its owned paths. It grants read-only repository contents, uses pinned checkout/upload actions, checks out the event SHA with credentials unpersisted, and compiles in a fresh temporary directory. It does not change source, branches, contribution manifests, blueprint records or the common project checker. It does not install project dependencies or bootstrap Lean.

The archive is the official compiled Lean 4.36 Linux release. I independently fetched official asset metadata for ID `755416458` from `leanprover/lean4`; its name, browser URL, size 607,649,028 bytes and digest `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` match both workflow and driver. The archive is downloaded without authentication, verified before extraction into its own temporary directory, and reverified by the driver. The driver also checks the exact compiler and shared-library hashes, Linux/x86_64 platform, prefix and toolchain declaration.

The driver binds HEAD to GITHUB_SHA, copies the workflow and all source/manifest/driver inputs into evidence, clears inherited Lean path/sysroot/toolchain overrides, sets the standard-library path, and copies only CodecCheck.lean into a new work directory. Its only import is Lean. Before/after checks cover the tracked diagnostic inputs and the actual copied compiler input. Assertions cannot be disabled with Python -O. I parsed the Python source successfully without executing the driver.

## Exact helper and fixtures

I independently checked that CodecCheck.lean starts with `module\n\nimport Lean\n\n` followed by the exact V1 helper slice from `open Lean Elab Command` to immediately before the original preceding capture-option command. That slice is 26,910 bytes, SHA256 `0cd76fa06ec996797f17897aad510e0b9d77d62851482f12303521c87a28bff9`, at frozen-source byte offsets 1687 through 28597. The remainder is the separately reviewed fixture harness. The six-origin project audit command and project imports are absent from the compiled file.

Eight successful serialization fixtures exercise the nonmetadata Expr constructors, all binder annotations and names, both let flags, ordered max/imax and constant universes, structural numeric/string/hierarchical Names, an integer above machine precision, escaped Unicode and NUL, shared subexpressions, and ordered declaration universe parameters. The 32-step shared-expression fixture requires exactly 33 expression nodes. A ninth successful fixture checks the SourceInfo ambiguity used to motivate rejecting metadata; it does not count as a serialized type.

Four serializer rejection fixtures cover empty metadata, metadata after a shared clean child, and two syntax-metadata values. The exception handler requires the specific metadata-preflight error prefix; an unrelated error cannot satisfy rejection. The decoder metadata fixture requires its exact metadata error text. The harness enforces nine successful labels, eight successful payloads, five rejection labels and one final diagnostic summary.

This is meaningful API/constructor coverage, not an exhaustive malformed-input test suite or a check of any actual JainFirst kernel type. The independent V1 schema review and eventual original-artifact reconstruction remain necessary.

## Success and evidence boundary

The compiler uses `-DwarningAsError=true -j1 -M2000`; the driver imposes a six-minute process timeout and the workflow a twenty-minute job bound. The driver requires a zero exit, no timeout, stable source inputs, both fresh .olean and .ilean outputs, and exactly one parseable summary with the expected schema, true codec diagnostic result, false proof acceptance, and exact ordered fixture lists. Duplicate JSON keys and nonfinite constants are rejected by its parser. Source, full compiler log and output hashes are included in the diagnostic result; the artifact upload runs even after failure where evidence exists.

The reported child maximum RSS is the process family's observed statistic for this diagnostic, not headroom or peak memory for the earlier proof worker and not an estimate for the full project Audit. The diagnostic's synthetic Expr values need not be well-typed mathematical terms, as its source explicitly states.

A successful result can qualify this exact helper's isolated elaboration/fixtures only. It cannot qualify actual project origins, twenty required full kernel types, recursive axioms, the mathematical contract, the seventh consumer, or a blueprint status change. Any source change following diagnostics requires a new byte-bound review; this approval does not authorize silently replacing the active raw-type Audit.

