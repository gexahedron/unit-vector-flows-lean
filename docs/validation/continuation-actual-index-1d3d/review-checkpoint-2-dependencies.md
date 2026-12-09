# Independent review: checkpoint 2 dependency qualification

Reviewer: `/root/paper_gap_review`; qualification/build implementation owner: `/root/cache_and_build`.

Conclusion: **the checkpoint is internally coherent as a record of source-qualified dependency reuse and strict dependency compiler progress. It supplies no owned-root or mathematical acceptance.** No active namespace, build state or driver was changed during this review.

## Reviewed snapshot

All paths below are relative to `docs/validation/continuation-actual-index-1d3d/checkpoint-2/`.

| File | SHA256 |
| --- | --- |
| `tooling/qualified_build.py` | `044e9d5f4eb2ca9c4babf1af05267b9ec89211aef8d41c2d7bef026e021c19d4` |
| `tooling/dependency_scout.py` | `68021751b96db992872efb7d83d836a055a9f094bdf83473fbcf625d4607f227` |
| `qualification.json.gz` | `be3391b8fc8a0133c4dceec61c97ef2926750021635b69a8b8dd9baf7df44862` |
| `manifest.json` | `8a33ffa99b82160f0ae3f0dbbfed1dc9eadd1ea9b3cfcc33add99699e724203c` |

## Independently checked evidence

- All **68** files listed by the checkpoint manifest match their recorded SHA256 hashes and byte counts.
- The qualification manifest contains **2,918 project modules** and **8,290 external modules**. Every qualified module records the six expected output identities: `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig`.
- The qualified project subset is closed under the recorded project import edges. There are no missing external modules in the qualification report. There are **182** excluded project modules, all explicitly excluded because they are not in the source-identical producer graph.
- All **25** completed receipt records in this snapshot have exit code zero, stable inputs and the same pinned compiler hash. None is an owned `ContinuationActualIndexAttachment` root. The memory-aborted predecessor attempt is preserved separately and is not included in the passed count.
- The report identifies the inherited producer as workflow run `48236704589`, with its proof commit and compiler hash. This review checked the internal hash binding and driver checks, not a new independent authentication of that historical hosted run.

## Driver logic reviewed

Preparation checks the pinned compiler and external inventory, the producer metadata hashes, the no-build/rehash provenance flags, current configuration identities, exact package revisions and clean tracked package source. Project reuse requires current source identity, matching direct project imports, all producer source-input identities, six preserved output bodies, and a coherent project dependency subset. The private namespace points to those retained bodies without overwriting them.

During the sequential build, qualified modules have their current source and all six output hashes rechecked. Nonqualified modules wait for their graph predecessors. A diagnostic compile runs with warnings as errors, one worker and an explicit memory limit; the receipt records the actual command, source identity, Lean-reported import outputs, six resulting outputs, log identity and before/after input stability. A shared file lock serializes preparation and compilation. None of these diagnostics is labelled as original-action acceptance.

## Limits before final acceptance

The checkpoint documentation correctly requires a refreshed graph after later source additions and a separate fresh owned-root/original-contract gate. The source parser assumes normal single-header import syntax and is a planning aid; actual compiler import output is also recorded for each fresh diagnostic.

Two narrow hardening points should be handled by the final acceptance workflow or any future broader reuse of this driver:

1. Reusing an old local `passed` receipt checks its source, imported output bytes and output bytes, but does not itself revalidate the receipt's stored compiler/strict-command/log hash. The 25 receipts in this snapshot were independently checked for the pinned compiler and successful strict command, so no current mismatch was found.
2. The source graph deliberately excludes built-in Lean/Std/Init modules from its project/package qualification. The compiler binary is pinned; trust in the accompanying built-in toolchain artifacts remains part of the toolchain/final acceptance provenance rather than a new claim proved by this manifest.

These observations do not promote or invalidate any mathematical theorem. The action remains Open and no owned fresh root is accepted by checkpoint 2.
