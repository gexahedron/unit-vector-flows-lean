# V2 hosted reviewer: explicit expectation change

**Status: reviewer preparation only. No v2 proof artifact or compiler result has been reviewed.** The original v1 reviewer and historical first-run evidence remain unchanged.

## Exact new binding

| Input | Commitment |
| --- | --- |
| Previous proof source | `f7a5042f886387b56f6c3574d0072e1dee2bdaba` |
| V2 proof source | `a1113b5bde6e6669eb5b136d78dc00b29b17b7c5` |
| V2 proof tree | `9ef513b9b119d05c339f8c7ebc9b4872f7f09d71` |
| V2 controller | `6fc5ecb5227f2817c61dffc20d75f2b32527dbdd` |
| Expected run / attempt | `48349680760` / `1` |
| Expected job | `148466444110` |
| Workflow Git blob | `e999bbeca84faf31b1e70d5e285f5732e767e7f7` |
| Workflow SHA-256 | `2d3de3b753ddb58225de213c3abffa72232e8c85b75015252404f3e0fd1691b0` |

An independent GitHub file fetch at the immutable controller ref returned the same workflow Git blob as the local v2 YAML. Its sole change from the previously reviewed controller is the exact proof SHA. No build, cache, source-binding, receipt, audit, or publication command changed.

## Six reviewed proof-source changes

The immutable Git diff contains exactly six changed Lean files. Every before/after hash matches the existing source-review addenda. The documented syntax transformations were independently reconstructed and reproduce each new file byte for byte: real zero type annotations, explicit `Floer.closedStrip` qualification, the existing almost-complex-family definition visibility import, and explicit `exactEndpointLocus` arguments. There are also 23 evidence/documentation path changes between the two proof commits; all are listed in the JSON record.

| Lean file | Before SHA-256 | After SHA-256 |
| --- | --- | --- |
| `CentralMoving.lean` | `3d10f712369bde1af02292fade594a7709523ec4cda26bdab0766a37645de5ae` | `b78ffff7ad4c62aaa479835e0d6c87b89fd6c8c69115ddf55caecbcdc8dd9a7a` |
| `CentralPaperGeometry.lean` | `88920adfe73d2b44c661e9b71d73dc11521fd9c19c81157f5136f076bab869e0` | `96d66420e5e6c4a7a24ee9ca3284bc8617459bf738a7d57cf4182895ce1671ad` |
| `CoherentFamilies.lean` | `2ef09229d6667b6111d76d20fde09175ff4ca5de4dd0fa29a6610152d71a9024` | `8bb6de3a4ab7e05b69faca10ace8f0eeb69fc4f4cb2bc8595a7bdf350b1df552` |
| `EndpointEquation.lean` | `f1f773e9eca2f6943169b0bf7c2880936bc3c72c040fa296036902392987af19` | `74d3b31c6bae2fc3f34d1e488ba0f6757048de0c4d6621d37a33e6d0797a359d` |
| `EndpointJets.lean` | `3d29ac867aedaae5cda14164630afd9bf48c3180c136182baf206f141fc718ec` | `1efd60c273d37c3455817f67f4da9f1a9ae855a5903c83e0d40a349484d01100` |
| `EndpointPaperGeometry.lean` | `efc7a576e6a278cfaac590721fdb5f0034ff1f63abfbc8e7177ef6113a13c7d3` | `17d901cc08aaa22e9eab10fbac170f13aa746359eb24daec6ebbdfac58f3612d` |

The review addenda are separately bound to publication commit `e6f8442e67d7ec9d6b9f9218b5f3c37a88901902`; they postdate the corrected proof commit. No claim is made that they were already present inside that proof commit. The generic core's eleven implementation modules and audit remain byte-identical to `4848456843782382b90792591314deb333c6749e`. The application manifest, `ApplicationAudit`, common checker, gate, package lock, and toolchain/configuration files are unchanged.

## Reviewer change and unchanged acceptance requirements

The new file is `review_hosted_evidence_a822_v2.py`. The frozen v1 file is preserved at SHA-256 `98a21f4ab63c3a66d9b96ff15838b4a106197c04bfe026f73cd249cae236c3d6`. The v2 helper has SHA-256 `2f114e29934ec99e3ac095ae1bc77cfe6e24ccd5ffe3d84856a77747f4b62562`.

Mechanical AST comparison shows **14 unchanged functions/classes**, including the source-closure, archive, plan, strict-receipt, imported-byte, output-facet, and emitted-audit checks. The only modified functions are `main` and `review_artifact`. All **23 prior artifact assertions** remain in the same order. Two additional artifact assertions require the exact job API snapshot and bind its job/run/attempt/controller/branch/name. A new top-level identity check rejects attempts to override the frozen controller, run, or attempt. The additional output fields record the job snapshot and reviewer revision. The underlying report schema remains compatible with v1.

The source-only preparation completed successfully for **3,314 project source files**, twelve implementation roots plus `ApplicationAudit`, **44 public heads**, **10 printed definition contracts**, and **12 dependency fields**. This does not execute Lean or establish any new theorem. The artifact verifier still requires complete fresh receipts for all thirteen owned roots, stable sources and actual import inventories, every recorded output facet, the actual emitted public/contract/dependency/origin/recursive-axiom audit output, and separate review of the original mathematical contracts. No acceptance criterion was relaxed.

## Files and commitments

| File | SHA-256 |
| --- | --- |
| `review_hosted_evidence_a822_v2.py` | `2f114e29934ec99e3ac095ae1bc77cfe6e24ccd5ffe3d84856a77747f4b62562` |
| `hosted-review-helper-v2.diff` | `3b9464606e02ae4fb5dae8ce43fa7771b7677255f5de0d494b536f52e3eda13d` |
| `hosted-review-helper-preparation-v2.json` | `954e4cc243ea62be4132486c0cace4533947e528ee7d631aa972722e6781518e` |
| `hosted-reviewer-expectation-addendum-v2.json` | `5e2203388abbdeac747a73688f2298b5937b8477bab242f8937908e4ac4d00b5` |

Once an authentic v2 artifact exists, run the v2 helper with its independently obtained archive digest and matching producer, artifact, and job API snapshots. The newly required argument is `--job-metadata`. The helper performs streaming ZIP inspection and writes review reports without extracting duplicate large audit logs or downloading the reusable checkpoint.

No local compiler rerun, repository mutation, GitHub write, or v2 artifact acceptance occurred during this preparation.
