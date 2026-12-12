# Forest I15 bounded diagnostic inventory owner receipt

Status: source-bound diagnostic preparation only. The full conservation action remains Open. This layer identifies no missing type-class instance, makes no proof repair or compiler-acceptance claim, and authorizes no ref, workflow, or status mutation.

## Exact objects

- Input I14 effective inventory: SHA256 1e7ad6ee75d3a7d85a35fc7b9b386c8dfb5cfb2123749909c072097d21c0791d, 592614 UTF-8 bytes.
- Bounded delta: eddd7ddddb3bb4abe4cb8d699947041121a98428.
- Pure resolver: 79d33ef6ca93d5c630d4e4e642ed3b7693ad5f24.
- Single replay and inverse receipt: a86592ffe4e104de8ca17213e969029acc27db9e.
- Output effective inventory: SHA256 710c64c189afeb0dfee6cb07354bfc1ea5f5c5126defb981922f0982f0938f2d, 599165 UTF-8 bytes; 506700 implementation-source bytes.
- The expanded output is saved locally at recovery/forest_effective_710c6.json. It has not been published.

## One changed source

OriginalCylindricalForestClassConservation changes from 8001d375786703fac5669136c99ba84dc9aa134a to 3db4b48add7bb2b522efbe2537edb8dddf0453de. The latter has SHA256 19953af065935ef48902459dbb66fbfe85948e898db11666e3a9fd806338e60a, 9836 UTF-8 bytes and 182 physical lines.

The complete source difference is the 33-byte scoped line `set_option pp.rawOnError true in\n` before the existing theorem documentation. Removing that exact insertion recovers the complete executed source. The public theorem moves from line 87 to line 88; its entire header and proof stay byte-identical. Both local instance declarations remain byte-identical at lines 73 and 76. No import, namespace, hypothesis, result, private declaration, instance body, heartbeat, guard, or validation gate changes.

Source-owner evidence is 5c93aabe9c42fd61274851d86548d6f82e0d271b / machine 5284621dc955d7414c746d074bc0e7e2151a9ea6; independent source review is 387bd0aaacb583a9fcc5281a6851e161c8097a9f.

## Bounded metadata mutation and exact preservation

The resolver changes one module's source identity, size, physical-line count, and nested public position; one global public source reference and position; the two local-material source references; and aggregate implementation bytes from 506667 to 506700. It adds only the new failed-execution/diagnostic provenance and updates the base source commit/tree to the actual failed I14 checkout.

The 44 other owner records, all 138 complete public header strings and hashes, all 34 complete material declarations, all material positions, all 20 generated members, and all imports/modes remain exact. The scope remains 45 owners / 138 public declarations / 34 material bodies / 20 generated members / 46 fresh roots. All 24 protected sections and every prior history record, including the I11 WB readiness and I14 provenance, are preserved. Source line counts and theorem positions change only as stated; no claim is made that the inserted source text is unchanged.

One resolver replay matched an independently assembled allowed-field output byte-for-byte. Its explicit full inverse recovered the exact I14 serialization, including historical records, key order, and final LF. Source Git/SHA256 identities, the complete source insertion/inverse, full theorem, both local instance blocks, and their actual positions were checked. The final output was read back locally and rehashed. No import-graph walk or additional fixtures were performed.

## Actual failure and current controls

The observed failed input is f80a79fcadecdedfc8d07fcbf636192ab8349f7f / tree 231694a1c9d3a25893b9c199849ee569aabcc589, run 48855320717, job 150231402469, attempt 1. Normal compilation failed before strict/audit execution. The sole owner diagnostic at 109:12 still could not print the missing type-class instance and explicitly requested pp.rawOnError; the previous TLU error was absent.

This layer binds complete packet 8c3ccb2d9e5e2eb22dc625b2f44c9a009cd19097, canonical manifest c803568bd565b59bc129b2d8b6cf5223bf2e8ad6 and raw SHA256 efbcc2cb45442efd6aff739603308d6861fb3cbe8bc3ec774bcf89f4c207a4d2, source/cache receipt be5e8baa6ff2cc4f4d3002f80898673aa8ea890e, unchanged-primary rejection afda1076c110246cf685fb6f53a419b54250546a, and root terminal review 4fff60a5209b3165d9484ac02de6d6f075f40527. Their already completed raw/API/cache checks were not repeated.

Historical controls remain historical. A separate actual source/control binding must bind audit 349ef66b1c942441745506b3730151e09aaf21f1, manifest df650237198426628ff024a67cd03addde8faf7f, material selectors 2dcc2aa0891d211c0267ad0da0c8a17501086948, and the unchanged primary/independent validators. The prepared launcher is 0ea86e862f71b77b1def48e623c91cb6624683c7, proposal 3fedcea864a918bf63933d4b040c5c347455d32c, paired review bdb6f97467835d291537918fcb7a7cb160186df7. Its authenticated producer is actual failed I14 progress, not accepted mathematics.

All three bounded delta/resolver/replay objects were fetched back and matched their complete local text and Git object identities. This owner receipt adds no acceptance gate or new proof obligation.
