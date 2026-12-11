# V3 hosted reviewer: explicit expectation change

**Status: reviewer preparation only; no v3 artifact or compiler result has been reviewed.** Historical v1 and v2 reviewers remain unchanged.

## Exact new binding

| Input | Commitment |
| --- | --- |
| Previous proof source | `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5` |
| V3 proof source | `d7fb9df953793c57c7c4a6517ccfb7807d689367` |
| V3 proof tree | `f38507fffece8389ac9aa270e10e9c29e66991b4` |
| V3 controller | `947d7f8a2ff1a7ed992a3d49a1ba38ee1265e9d0` |
| Expected run / attempt | `48353509202` / `1` |
| Expected job | `148480252678` |
| Workflow Git blob | `430520e65c7ec57f5a66534b69ca025598514bfe` |
| Workflow SHA-256 | `30f5865d2669e9bb43098be5cfa5b4dc8f4b9669bfeb7f83ddabc80768bf2b71` |

An independent GitHub file fetch at the immutable v3 controller ref returned the same Git blob as the local v3 workflow. Its only change from the reviewed v2 controller is the exact proof SHA. The cache, build, source binding, receipt, audit, and preservation commands remain unchanged.

## Three source changes and independent review bindings

The immutable Git diff has exactly three changed Lean files; all other changed paths are prior evidence publication and documentation, listed in the JSON record. Each source's before/after hash matches its independent review. The author addenda agree as well. The reference-source hashes cited by those reviews were checked against both immutable proof commits and are unchanged.

| Lean file | Before SHA-256 | After SHA-256 |
| --- | --- | --- |
| `CentralPaperGeometry.lean` | `96d66420e5e6c4a7a24ee9ca3284bc8617459bf738a7d57cf4182895ce1671ad` | `6a4d8b4bcec5970da56bee12b9fa943f8d56b89042768174caaa616082149296` |
| `EndpointPaperGeometry.lean` | `17d901cc08aaa22e9eab10fbac170f13aa746359eb24daec6ebbdfac58f3612d` | `35f6ca2a1b9a217fb068dd14695e9471ac4a96673bb4d0b01e1c14d82400ecde` |
| `RetainedFamilies.lean` | `a490924b658bc556929ad1d1722e48c272d98c8a4d0fe063cab210cb82ef58e0` | `6842ac55d1690acf34f02d85cbaf4f914f7becf9f4e5b35f6462c10910464c7a` |

The independent central review binds removal of the failing local `hf` notation, inlining its identical nondegeneracy proof, and qualification of the selected moving track. The independent endpoint review binds qualification of the same selected track and replacement of projection notation by the identical explicit `BraneData.support` application. The independent retained-family review binds enabling the existing generic finite-dimensional instances, qualification of the existing isometry theorem, and literal expansion of the moving model/target aliases. These are source-review findings, not claims that the corrected files have compiled.

The corrected source blobs are durable at the v3 proof commit. The five bound review/addendum files were still outside the repository when this expectation update was prepared, so this report does not assign them an unverified publication commit. Their exact hashes are recorded in the JSON addendum for subsequent publication.

The original generic core's eleven implementation modules and audit remain byte-identical to `4848456843782382b90792591314deb333c6749e`. The application contribution, `ApplicationAudit`, common checker, gate, package lock, and toolchain/configuration files also remain unchanged.

## Reviewer delta and acceptance requirements

The v3 reviewer changes only five identity constants (`PROOF`, `CONTROLLER`, `RUN_ID`, `JOB_ID`, and `WORKFLOW_BLOB`) and two version labels in `main`. **Fifteen functions/classes are AST-identical to v2, including the complete artifact verifier.** Normalizing the two version labels makes `main` AST-identical as well. Every assertion and acceptance decision is unchanged. The v2 requirements for an exact job API snapshot and non-overridable controller/run/attempt remain in force.

Source-only preparation succeeded for **3,314 project sources**, twelve implementation roots plus `ApplicationAudit`, **44 public heads**, **10 definition contracts**, and **12 dependency fields**. No Lean process was launched. The v3 artifact must still provide all thirteen fresh-root receipts, stable source and actual-import inventories, recorded output facets, and actual emitted public/contract/dependency/origin/recursive-axiom audit output. Separate review of the original mathematical contracts remains required.

## File commitments

| File | SHA-256 |
| --- | --- |
| Preserved `review_hosted_evidence_a822.py` | `98a21f4ab63c3a66d9b96ff15838b4a106197c04bfe026f73cd249cae236c3d6` |
| Preserved `review_hosted_evidence_a822_v2.py` | `2f114e29934ec99e3ac095ae1bc77cfe6e24ccd5ffe3d84856a77747f4b62562` |
| `review_hosted_evidence_a822_v3.py` | `19a8f0ed3d21a4d7d2f6fe54f6bf0dcfbe6e0a01c2f1398e8f214b55e5478327` |
| `hosted-review-helper-v3.diff` | `25c0f4f44d48fb1176d6328044146b8d9950d913736e268b2a54b3aeb32c1f70` |
| `hosted-review-helper-preparation-v3.json` | `7f23bb3e81c037de53fd3fa779af5dc0aa4188d95244dcac2c319cb90496f876` |
| `hosted-reviewer-expectation-addendum-v3.json` | `da66e800c97553eca19504f13aa71d603b3c69af5e41ae3d8a7e2def11df8551` |

The v3 invocation retains `--producer-metadata`, `--artifact-metadata`, and `--job-metadata`, together with the actual artifact path and independently obtained ZIP digest. It performs streaming review without large checkpoint downloads or duplicate audit-log extraction.

No local compiler rerun, repository mutation, GitHub write, or v3 artifact acceptance occurred during this preparation.
