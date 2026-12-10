# First final42 validation: complete failed-build diagnostics

This directory preserves negative evidence for proof `5b631bfd1b41d27576d5ade59a52defca1bcaf21`, validated through workflow commit `677a9aed8b042da1d80f723ba222b1a40999d3b9`. It grants no proof acceptance. The source has since received separately reviewed repairs; this packet is not a result for those repairs.

## Producer and original diagnostic packet

The fixed producer is Actions run **48578169098**, attempt **1**, job **149264229927**. Its incremental build failed; the fresh proof phase did not run. The ordinary current diagnostic collector succeeded, followed by checkpoint preservation and packaging.

Original diagnostic artifact **16423219545** is 15,592 bytes, with provider and actual ZIP SHA256 `4f16a8581994c8c81b27725b31cc4c6b2f3e0bd8d3bfd0b1f5171485900020ee`. The read-only helper verified those bytes, the exact early plan and all 49 source/config bindings, then exported the three JSON files below losslessly. Their complete reassembled bytes were separately hashed in the JavaScript orchestration runtime while the workspace was offline, using a SHA256 implementation, checked against the standard `abc` vector and the helper's exact file digests.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| diagnostics.json | 20224 | `0e98f54e987eeee16b370af2ed6c1c9b3380378feeb78117ed22bee9da36d5af` |
| summary.json | 11366 | `eda935a2aeb8ea017030b10eea5034a86d571be8e1148dcfa06d43c9e34c9147` |
| reader-report.json | 49826 | `83e7e85ac67114618ec2b4a49334a9f3dc5e2d58122e2a9f37e97e1f5ac957cc` |

The diagnostic packet records **16 headers**: eleven source errors, four warnings, and the final build-failed message. Nine source errors concern the compact limit/operator modules; two concern `MovingEndGeometry.lean` lines 63 and 64, where the proposed `linarith` proof does not discharge the displayed goal. The four warnings are unused section-instance binders in `RawSection`, `RawEnds`, and `RawGeometry`. Individual contexts are bounded; the packet's top-level capture flag is false, while the last end-geometry context explicitly marks its long following audit line truncated. This packet does not contain a complete audit inventory.

## Partial reader result

Helper commit `9960a111502b9f0f06993aaee75c48cfb6c7b7b5` ran as **48590985962**, attempt **1**, job **149310503833**. It failed while reconstructing the full job log. Its retained artifact is **16425988328**, 75,598 bytes, provider SHA256 `3f93a27d7cd784e18a3c8fb09be98bfc5c750a4951af8ae3907dde32344ba458`. That artifact's ZIP bytes have not been independently downloaded in this review.

The reader honestly reports `complete: false`. It retained only 2,659,747 incremental bytes, whereas the producer receipt requires **25,997,303 bytes** with SHA256 `9592801e21f4a3987226cc0ddb3472cdb0f2b22d69e90729449bad61e94eaf2b`. No partial incremental log or partial audit is accepted. Its five listed pack receipts are infrastructure-test fixtures under `/tmp`; none is the final repository checkpoint receipt.

A later inspection of the helper's own complete decoded log observed UTF-8 byte-order marks immediately before timestamps at the start and at a concatenated segment boundary. The reader's strict timestamp parser did not permit this format. Its error wrapper then replaced the original scanner exception after intentionally terminating the request process, so the exact original exception was not retained. The observed formatting defect is a supported explanation, not a recovered exception trace.

## Completed readback

The narrowly scoped reader repair `45ffd470ea661f52b85d767086a6353275097e54` succeeded in run **48593682425**, attempt **1**, job **149320256887**. It normalized exactly **five** GitHub BOM prefixes, preserved the untouched raw-stream hash, reconstructed all **25,997,303** original incremental bytes, and matched their original receipt SHA256 exactly. The complete raw job stream was **26,182,203 bytes**, SHA256 `9eb5c3472eba8e50a5ea68fc19d9f1d7cf47986aa9d5fc60ae864de6d8618c18`.

`compiler-bodies.json` contains all **16 complete warning/error messages**, 7,658 bytes, SHA256 `1f9a0a2758c79aa06b571e4eaf2c0ffc8e900cfefecf1dbfaf16b3d3684292e0`. `complete-reader-report.json` preserves the full successful readback report, 52,859 bytes, SHA256 `c1268097f5cdd813ea844defa70981311ed5073ff0c04799fa6b7bb192ab269d`. Both files were independently reassembled and hashed from bounded lossless chunks, as were the unchanged original diagnostic and summary files.

The full stream also corroborates exactly one final repository checkpoint receipt: **3,903,830,046 bytes**, **107,295 files**, SHA256 `19a8ab5d32919b2168de85a34295fc3695c151e11d6d34312081c368c427c7ee`. Infrastructure-test pack fixtures are excluded. This corroborates the producer's receipt; it does not itself replay or rehash every checkpoint member.

The successful helper retained the complete compiler log and all receipts in artifact **16428301115**, 498,931 bytes, provider SHA256 `f3cee411087ddbcb1e47a9579891c688f77a41834eda072cc43730c0b23aa40d`. The artifact ZIP itself has not been downloaded in this review; the small files' actual contents and hashes were verified through the bounded log transport. The 25 MB compiler log stays in that artifact and is not copied into the repository. `readback-provenance.json` records the fixed identities and scope.

## Scope of this evidence

These records establish the fixed failed attempt and its bounded diagnostics. They do not establish a fresh theorem build, completed recursive axiom audits, a formalized action, or acceptance of any replacement source. The successful readback establishes complete negative compiler diagnostics and corroborates the final standard pack receipt. It does not convert the failed producer into a successful proof gate.
