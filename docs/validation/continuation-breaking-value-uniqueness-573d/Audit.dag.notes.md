# Proposed lossless raw-expression reporting repair

Status: draft only. The production Audit at commit 8c998850b742fd914948b36512b6493a35994093 remains unchanged (SHA-256 732abeac4885ad4ec64d962d9ba4cc1da78545e553993d509174fe10aaf98e88). This draft is not proof or compiler acceptance.

Draft Audit SHA-256: fbc39d5bac92b81dd1b2496e64cb5ec514e4bb682753f49e5e6f62cc8241d852.
Draft Git blob: 968f79d274c6726bcab3292e79c32e4b4ed8c927.

The parent observed a concrete hosted Audit failure after approximately 405 seconds and enormous expanded raw-expression output. The original retained log and terminal diagnostic are still being retrieved. This draft must be assessed against that evidence before application.

## Representation

Every existing public type, definition body and proof-field body retains its unchanged full readable representation. Its old raw tree string is replaced by a versioned object containing a root id. Complete raw data is supplied by streamed CONTINUATION_VALUE_UNIQUENESS_EXPR_NODE JSON rows. A single global postorder table uses consecutive integer ids, with each child reference strictly smaller than its parent. The final TOTAL includes the exact node count and number of semantic root references.

Exact object identity is used for interning, through Lean's official PtrMap Expr Nat. Its keys retain strong references to actual Expr objects, so addresses cannot be reused while the table lives. No ordinary Expr equality is used: that equality deliberately ignores binder names and annotations. The private audit helper uses unsafe pointer operations only for this traversal cache, with no modification to mathematical declarations or compiler checks.

Each Expr constructor is represented explicitly, including binder names, binder kinds, let nondependency flags, projection names/indices, literals and ordered metadata entries. Names retain anonymous/str/num constructors; universe levels retain zero/succ/max/imax/param/mvar structure. Decimal Nat/Int payloads are strings, so arbitrary precision survives JSON transports. Metadata retains all six DataValue constructors and complete Syntax, SourceInfo, Preresolved and raw-substring fields, including original backing strings and byte positions. Computed caches are not constructor arguments.

The current draft leaves all four actual origins, recursive standard-three axiom checks, closed-expression checks, 35 required public heads, the constructor, all 15 field kinds, all 11 contract definitions, all originating definition bodies and nine proof-field bodies unchanged. It leaves the human-readable renderer and no-elision checks unchanged.

## Independent checks required for the proposed representation

The independent reader will require exact schema fields, consecutive unique ids, backwards child references, all complete required roots, final count agreement, reachability of all nodes from semantic roots, and structural closedness reconstructed from the graph with correct binder adjustments. It must preserve the complete raw table in the authenticated artifact; root hashes or summaries alone do not replace the table. Readable original-contract acceptance remains a separate review.

## Concrete limited execution

The serializer helper compiled with the pinned native Lean binary and warnings as errors. A separate fixture then exercised all Expr constructors, all binder kinds, different alpha-equivalent binder names, nondependency flags, hygienic/numeric names, all level constructors, duplicate/ordered metadata entries, all DataValue and Syntax forms, source positions and large integers. It emitted 19 nodes and 18 named roots in 5,518 bytes.

The actual fixture compiler exit was 0. Compiler SHA-256: db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00. The fixture source SHA-256 is ef0c4ecd4c0b976e042c691e14c9165544a2b635aaab234bbee308cfff231618 and its original captured output SHA-256 is 86b17966faa28fecb11c86265d172f4caad9dd5e638675f9c4a5d27e47615f04. This is reporter validation only; the full project Audit has not run on this draft.
