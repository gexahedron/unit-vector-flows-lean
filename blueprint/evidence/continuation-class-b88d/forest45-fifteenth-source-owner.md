# I15 declaration-scoped raw error diagnostic

Status: diagnostic-only source candidate. This does not identify the failed type class, claim a proof repair, or claim compilation acceptance. The original conservation action remains Open.

## Exact source and actual failure

- Path: JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalForestClassConservation.lean
- Executed source: 8001d375786703fac5669136c99ba84dc9aa134a.
- Candidate: 3db4b48add7bb2b522efbe2537edb8dddf0453de.
- Machine report: 5284621dc955d7414c746d074bc0e7e2151a9ea6.
- Actual complete I14 diagnostic packet: 8c3ccb2d9e5e2eb22dc625b2f44c9a009cd19097.
- Executed commit f80a79fcadecdedfc8d07fcbf636192ab8349f7f; run 48855320717; job 150231402469; push attempt 1.
- Canonical raw SHA256: efbcc2cb45442efd6aff739603308d6861fb3cbe8bc3ec774bcf89f4c207a4d2.

I read the complete failed-owner block at raw lines 2470–2486. Its only primary error is source 109:12, failure to synthesize a type-class instance followed by failure to pretty-print that type. The later guard and printed sorryAx are cascades. The prior locally-uniform readback error is absent from this complete actual block. No strict phase or fresh audit was reached. The missing class has not been established, and this record does not label it AddCommMonoid, Decidable, or another guessed instance.

## Single exact edit

Insert exactly `set_option pp.rawOnError true in\n` before the existing theorem doc comment, at new line 79. This adds 33 UTF-8 bytes and one line. The theorem moves from line 87 to 88; the two material local instances remain at lines 73 and 76. The axiom guard and print move from lines 180/181 to 181/182 with their text unchanged.

The whole-file forward reconstruction and inverse deletion are exact. The complete theorem statement and proof are byte-identical, including the finite sums, original maps, original chosen packing, full dependent payload HEq, strict clock, and conservation conclusion. Its canonical full-header SHA256 remains 9c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d. The entire declaration SHA256 is 16a7afd4e4d829baa68d6fb0909c0455acd679d4f588a6502b1009ecf225b1ae.

Both full local instance declarations are unchanged, with SHA256 23eaee479d422c4d83007a4a2f4630255bc8486cc3a70bac34f220f985bc53ec and be55b2ed65efbdf426ff180f99d114a9f44c95fa9875a397cce229d95c20141d. All imports, existing options and heartbeat limits, variables, namespaces, guards, and every other byte are preserved. No hypothesis, declaration, material body, or proof-control gate is added or removed.

## Pinned primary for the diagnostic option

I fetched and read src/Lean/Util/PPExt.lean at Lean commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9:
https://api.github.com/repos/leanprover/lean4/contents/src/Lean/Util/PPExt.lean?ref=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

Its computed Git blob is bf18da9fdfb1156bb3c29a81d50f5afa316a32bf; SHA256 is 75829f9aa1819a52c37e4c8d6e3d3ef6532dd32a099cc44f9836eeb5ee7fbf18; length is 5,451 UTF-8 bytes. Lines 27–30 register pp.rawOnError as a Bool defaulting to false and describe a raw-printer fallback after a pretty-printer failure. Lines 84–90 implement exactly that fallback and otherwise emit the message observed in I14.

The change is limited to this declaration's error rendering. It leaves instance search and proof acceptance intact. It is intended to expose the actual missing type on the next execution so that a subsequent repair can be justified by evidence.

## Exact source metrics and limits

Old source: 9,803 UTF-8 bytes, 9,608 UTF-16 code units, 181 physical lines / 182 split-LF entries, SHA256 cc0834866a07dd1edc592660aa5fb90f505411947464b12e9baeca2d5355ff6c.

Candidate: 9,836 UTF-8 bytes, 9,641 UTF-16 code units, 182 physical lines / 183 split-LF entries, SHA256 19953af065935ef48902459dbb66fbfe85948e898db11666e3a9fd806338e60a.

The candidate and machine report were saved as immutable Git blobs and fetched back exactly. No branch, workflow, live inventory, status, or activation was changed. This record carries the unchanged source semantics from owner 9206cf9234df13e33abd4e20c58f128851c0b3b4 and machine 8677f09086e605865372a4974586e46bbd2c70f1; actual successful compilation remains pending.
