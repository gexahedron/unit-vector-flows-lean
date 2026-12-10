# Independent source review: source-only receiver, first checkpoint

Recorded 2026-12-10 07:43 UTC. Repository: gexahedron/unit-vector-flows-lean.

## Result and scope

PASS for the bounded source adaptation in receiver blob 4558461c149b15609297e9144af930476c33e9e0, 39,833 UTF-8 bytes, SHA256 7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95. Baseline native V2 is a5ed2e83cc814538c9e3d9228a87deb4ff95a7ff, 36,799 bytes, SHA256 963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162. This is a separate source-only copy; the baseline blob remains unchanged.

The complete line delta was independently examined. It changes the description, replaces native/general-prefix scope constants with two literal presets plus scope_for, applies that selected scope consistently in pin/plan/inherited/compiler-completion checks and evidence selection, and records the preset and its root count in the result. No old ACTION, OWN_PREFIX, UPSTREAM_PREFIX, OWNED or ADDED_ROOTS identifiers remain. Unknown or missing preset names are rejected; callers cannot choose an arbitrary root count or namespace prefix.

This review is source analysis and immutable-input comparison. It does not claim execution of the forthcoming synthetic suite, a real archive reception, compilation, semantic audit acceptance, or proof acceptance. No job log or archive was downloaded and no branch/ref was changed.

## Exact preset and fixture bindings

Equation preset equation57 has exactly 57 distinct literal modules, including its Audit. Its action and singleton audit exactly match independently fetched manifest 34637f8f0330fb13d619571428a6630fedc696eb; its root set equals that manifest's 56 implementation roots plus the one audit. Coherent preset coherent12 has exactly 12 distinct modules, and its action and CoreAudit440d singleton exactly match manifest c4a69d28603ee89536dc94e66e75c0429e663cfc, whose 11 implementation roots plus audit form the same set. No broad prefix admission remains.

Synthetic source fixtures 5d9414cec33111aad2f5e2f29f8c676444d27991 were independently hashed: 35,439 bytes, SHA256 40802421dc5b2353265bf670a5e19539bd8794c5fda55dbcd6bd648f580e2c63. Both their source-hash and Git-blob key sets equal the corresponding exact preset. Every Equation hash/blob pair agrees with all 57 entries of source-inputs blob 8f47870f6ade6518df1b1848d4e51062403c8836. All 11 Coherent implementation hash/blob pairs agree with static-v9 blob 26452983efd3d475c43ca2f9964cf03dc2d2c648 read at head 206143bd1b3f29489196de7ed6fd1befb40ff8f9; its 64,029 UTF-8 bytes have SHA256 e3d5ed7081894ce87ddc66fd14fc1a2de764949d23f024acd7cccc08592c9247. The twelfth fixture entry is the separately reviewed CoreAudit440d blob 4be1cbfde0204b80fde00ea302c44fd39edf2c9b with SHA256 b5a0fcc747e743922ea940e52b8e9d84e3156fab45b4465137478d7153d6d0c6.

The receiver treats source-hash values as reviewed expected inputs; it enforces their exact names and equality to the actual archived plan/receipts. The fixture hashes are real source bindings, but the fixture and any constructed receipts remain synthetic tool-test data.

## Preserved joins and complete evidence requirement

Exact byte comparisons pass for the unchanged constants/limits/stream/range/path/digest/JSON/ZIP machinery; provider and runtime identity joins; every compiler-record and six-facet join; atomic output commit; and CLI. The complete diff contains no other transport or archive-policy edits.

Final mode still requires provider-reported run success, exact repository/event/workflow/head/run/attempt/artifact joins, expected raw provider-document hashes, and the pinned outer ZIP size/digest. The checkpoint must bind the exact compiler identity, runtime producer including GITHUB_SHA and GITHUB_WORKFLOW_SHA, source integration and cache-only acceptance marker. The complete archive is verified, every inventory member is read and hashed, unsafe or unexpected members are rejected, and the actual observed member set must equal the original full checkpoint inventory plus checkpoint.json. Selecting fewer exported modules does not substitute for original archive membership verification.

For the selected preset, the archived plan must contain exactly all 57 or 12 roots, the full expected source-hash map, the exact action, and the exact singleton audit. Compiler record modules must be unique and within this set. A final pass requires one passed record for every preset root, exit code zero, stable inputs, exact source/compiler bindings, strict warning/j1 flags, the original log hash, and all six original output facets joined by digest to checkpoint inventory. Inherited-input roots must equal the same complete preset, and the inherited-input ledger may not classify any preset root's facets as borrowed.

Evidence selection now retains a log and all six facets for every preset root, including its audit. Final completeness consequently requires 57 logs and 342 facets for Equation57, or 12 logs and 72 facets for Coherent12, in addition to the standard metadata. It does not keep only an audit root or a subset of definitions. The six suffixes remain .olean, .olean.private, .olean.server, .ilean, .ir, and .ir.sig. Result counts are derived from verified exported members, with the selected preset named explicitly. Progress mode remains distinguishable from final mode and cannot satisfy the latter's complete-pass requirement by omitting failed/missing records.

The emitted proof_acceptance value remains not-performed-independent-review-required. In particular, CoreAudit440d's retained wire prefix must still be reconciled against its actual command, source and 11-origin/68-required-head scope during later semantic review; receiver transport checks do not convert it into the original full Coherent audit or validate its theorem/definition semantics.
