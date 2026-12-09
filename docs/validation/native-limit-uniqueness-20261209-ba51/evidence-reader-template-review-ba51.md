# Independent review of the hosted evidence-reader template

Date: 9 December 2026. Reviewer: `claims_audit`. This is a new report of current remote observations after the shared workspace went offline. It is not a reconstruction of any lost JSON report and does not claim that a successful primary contribution or reader run has occurred.

## Exact reviewed template and checker

| Item | Identity |
| --- | --- |
| Unreferenced reviewed draft commit | `dea04ec1711a1baccf3817d5d55cb4f81632192d` |
| Workflow path | `.github/workflows/native-limit-evidence-review-ba51.yml` |
| Workflow Git blob | `a2a4ac7182646ef7a093a0133c8a07f79ba67e50` |
| Workflow bytes | 10,328 |
| Workflow SHA-256 | `fbea0a2de84b27390a4eb47eebfeac978c5c7f6fc492d382dcd92e4836bc65be` |
| Reviewed checker path in the draft | `tools/lean/verify_native_limit_evidence_ba51.py` |
| Exact checker Git blob | `79717635a650a9ec9347be5f6e57d5c3c415975e` |
| Exact checker bytes | 11,304 |
| Exact checker SHA-256 | `1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524` |

I fetched the workflow and helper at the exact draft commit. The helper is byte-identical to the already independently reviewed final checker. I also fetched the then-current primary producer workflow, Git blob `c11b7f18557491265ecc0ef2f6b062f9a3df04f3`, SHA-256 `580b0d597db53bb0e851f58554a22c3ba4e02942ef124f91993158cc92223d36`, and checked the required producer step names and artifact naming against it.

## Byte-exact recovery and original checker review

The checker was recovered from the complete prior tool output plus the two reviewed completeness repairs. Its recomputed SHA-256 matched the earlier recorded checksum exactly. Before computing that checksum, the pure-JavaScript SHA-256 implementation was checked against the standard empty-string and `abc` vectors. A GitHub readback of blob `79717635a650a9ec9347be5f6e57d5c3c415975e` returned exactly the same 11,304 bytes and the same SHA-256.

The original independent checker review was also reconstructed byte-for-byte, verified against its earlier checksum, saved as GitHub blob `69e77efabf3da5c0e8bb0746c9fb59dadf51161d`, and read back unchanged. Its suggested repository path is `docs/validation/native-limit-uniqueness-20261209-ba51/final-evidence-checker-review-ba51.md`. That original report has 5,337 bytes and SHA-256 `0ca3394bfed1f9d7455552ed0045b5ec3bcd2de59db54e9c275e4a378c226923`. The earlier companion JSON is not reconstructed or supplied by this recovery.

## Genuine failed-artifact rejection observations

Before the workspace went offline, I ran the exact final checker, unchanged across both checks, on two authenticated failed artifacts using their own exact producer bindings. These are actual observations from the retained tool outputs, not synthetic fixtures or new executions claimed during the outage.

| Producer run | Proof commit | Result |
| --- | --- | --- |
| `48255963264` | `36c9a48547da0447aadb1792494c67d8e2c8b7b5` | Exit 1: `AssertionError: Expected one complete fresh contribution, got 0` |
| `48249383041` | `57a9b6e0029f966c64e26fdbb4bba5df2d0d67c5` | Exit 1: `AssertionError: Unexpected primary contribution scope` |

The first artifact had the final 28+1 scope but its failed incremental build never produced a complete fresh contribution. The second artifact had an earlier, smaller contribution scope. The final checker correctly rejected both. These negative checks do not replace the required positive check on the eventual complete fresh primary artifact.

## Producer authentication and exact source comparison

The reader uses only `contents: read` and `actions: read`. Both checkouts disable persisted credentials. It copies and authenticates the exact reviewed checker before switching the checkout to the pinned proof commit.

The reader fetches the original run, job and artifact metadata from the specified repository. It binds the producer run and attempt, controller commit, expected push branch and workflow path, job/run relationship, successful source-binding/build/input-stability/upload steps, artifact identity/name/run/head relationship, and provider digest. It downloads the untouched provider ZIP and checks its SHA-256 and byte count against that metadata.

The ZIP extraction is bounded by per-member and aggregate uncompressed size limits. Absolute paths, parent traversal, backslashes, duplicate member names and symlinks are rejected. The extraction destination is new. After extraction, the reader independently checks the exact proof checkout commit and Git tree, requires the complete tracked-file set to match the producer's before-source binding, hashes every tracked file, and compares each supplied bound-source file byte-for-byte with that checkout. This extends the reviewed checker with an independent comparison to the full pinned proof tree.

The unchanged checker then validates all fresh roots, their earlier fresh owned imports, all six output facets, the latest-run binding, complete actual-origin audit rows, required public heads and recursively collected axioms. The reader does not compile Lean, execute source files from the proof, move a Git ref, commit files, or write to the repository through the API.

## Escaped Python source

The workflow contains no literal NUL byte. I inspected the actual fetched character codes of both relevant Python literals:

| Literal purpose | Source character codes |
| --- | --- |
| Reject a backslash in a ZIP member name | `[39, 92, 92, 39]` |
| Split the output of `git ls-files -z` at NUL | `[39, 92, 48, 39]` |

The first is a valid Python quoted backslash literal. The second is a valid Python NUL escape. The YAML block indentation leaves the heredoc terminators and Python top-level statements aligned correctly. This is a source review of the template; I did not claim a local Python or YAML execution after the workspace went offline.

## Output and transfer boundary

The checker writes its result at the location consumed by the next step. The reader adds its own controller, run and attempt, the original provider artifact ID and ZIP hash, and the exact checker hash. It preserves the untouched original ZIP alongside the provenance and result files.

The optional log transfer is limited to a 64 MiB archive. It emits bounded base64 lines with part indices, per-part byte counts and SHA-256 hashes, and the complete original ZIP hash. A larger archive causes the transfer step to request artifact download rather than silently truncating the evidence. The upload step runs even on failure, so diagnostics remain recoverable. A successfully printed result alone must not be confused with a completed authenticated workflow review; the actual producer and reader metadata still need inspection.

## Verdict and outstanding step

I found no blocking flaw in the reviewed template. Its required producer step names and artifact names match the inspected primary workflow; its paths match the final checker's actual output layout; and its escape sequences are valid. No validation gate was weakened.

Before publication, every placeholder must be replaced with exact metadata for the eventual passed primary run, job and artifact. The future real artifact must satisfy the unchanged full checker, and the reader run must then be authenticated independently. This report does not claim final fresh compiler acceptance, a completed exhaustive axiom audit, mathematical acceptance, or closure of the formalization action. The independent mathematical source reviews remain separate requirements.
