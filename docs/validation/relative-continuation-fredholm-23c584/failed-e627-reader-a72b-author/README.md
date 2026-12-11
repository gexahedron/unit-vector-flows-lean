# Fixed e627 diagnostic-reader author record

The immutable reader at `a72b0bec90f1a2a78a30b95a4de317a7930093f1` recovers negative evidence for the completed failed producer `e627232d6c13abebf4d5d03aef6feb030b3bc585`. It is an adaptation of the previously successful fixed reader216. The local environment was unavailable, and the sole completed-log connector fetch returned `Transport closed` without log bytes.

The first source step605 changes fourteen fixed identity/scope values and four explicit discovery/provenance blocks. The inner checkpoint identity is unknown: the reader will report a unique, strictly typed final pack record from the authenticated completed log, while verifying the independently known outer artifact metadata separately. It does not download or claim to replay the checkpoint archive.

The final a72 step adds only the 88-line observational index and report refinement. It retains full matching 43-root progress lines and bounded two-before/twelve-after crash contexts from the already length/hash-verified incremental file. A context's module list is only the last observed progress context. Missing progress is reported, clipping and overflow are explicit, and no crash-absence or fresh-log completeness claim is made. Any fresh collector log forces the overall result to remain incomplete because this reader reconstructs only the incremental file.

The complete compiler-body parser and all existing resource caps, report persistence, console export, final assertion order, and always-upload suffix remain unchanged. Incomplete readback still exports the authenticated original receipts and its explicit partial report before failing. The legacy FINAL42 frame labels remain compatible; the actual plan and source checks bind 43 roots, six audits and 50 files.

The author independently re-fetched the full immutable workflow, commit and one-file comparison. Removing the exact 88-line addition recovers605; reversing its explicit discovery blocks and fixed substitutions recovers the complete216 source. Both inverse checks, byte count, Git blob and SHA256 passed. The attached JSON retains the exact transformations and identities. Independent source review is `ce949a946715ce4af45ce92c32403a170177f64a`.

This record is source preparation only. It neither claims that the reader has run nor supplies theorem acceptance. The parent controls any one normal trigger; no active trigger ref was changed by this work.
