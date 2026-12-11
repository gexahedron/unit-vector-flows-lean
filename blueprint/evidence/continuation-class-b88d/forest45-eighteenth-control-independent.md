# Independent review: I18 forest material-instance controls

**Verdict: PASS for the bounded control correction. Actual normal and fresh compilation remains pending.** No implementation source, theorem contract, material obligation, branch, workflow, or action status is changed by this review.

## Exact reviewed objects

| Control | Executed input | Reviewed candidate |
|---|---|---|
| Lean auditor | 349ef66b1c942441745506b3730151e09aaf21f1 | 84632060d1c6971a0890135b46df7ead5f94d649 |
| Material selectors | 2dcc2aa0891d211c0267ad0da0c8a17501086948 | 489bef6960c50703cc27c6924d187c462689830f |
| Primary validator | ac3fa93cb04e3e3724d444fff2bf26ce7880b50c | b118ac184b27a8c32d7b8d362245ab50505bdbff |
| Independent validator | 3e1b3fe1e0a472b2934ad124f4c60001340c418a | 98214d41c6c68ab73016e143081db5012bbcd2d9 |

The reproducible local comparison is recovery/paper-I18-audit/check.py. Machine evidence **0ab38d48a73f35a7ce3f0d8e9d11c41afd49d7e8** records complete object hashes, byte and line metrics, each bounded region's before/after hashes, full forward/inverse equality, defining-source identities, and the unchanged audit tail.

## Actual failure and defining evidence

I independently read the complete I17 terminal raw for source c6c59bccc9267fbee956626a94090d487b94d430, run48874010954/job150297765089. It is 896,458 UTF-8 bytes with SHA25649ba068b38ca2afb0fd7d184e4c76c899d9db99c54b8439b5c753a08d979a211. The complete packet is f89d7a3e853d56f06cf4b0f69581f4a18c601e94.

Its sole failed target is the auditor. Raw line2641 reports the ContractibleSpace anonymous-instance selection failure. Normal output contains exactly138 PUBLIC records and29 CONTRACT records:19 public definition bodies and10 named-private definition bodies. No anonymous instance body, AXIOMS, ORIGIN, TOTAL, or actual fresh-phase result was emitted.

The expected contraction instance is excluded by the old selector's defnInfo-only branch. Pinned Lean611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, src/Lean/Elab/PreDefinition/Basic.lean, blob e6c592b64d5bc9a76de33518c22f31b56ac340a2 line213 explicitly creates a theorem declaration for an instance whose type is a proposition. The old body printer also accepts only definition declarations. The emitted error did not enumerate the candidates; this review does not infer an auxiliary-collision count from it.

The pinned mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 declarations independently confirm the exact distinction:

- ContractibleSpace is a proposition in Mathlib/Topology/Homotopy/Contractible.lean, blob e800a9424cec43919376ec4185ea2d9f33b9439e.
- IsManifold is a proposition in Mathlib/Geometry/Manifold/IsManifold/Basic.lean, blob2c081d80c7c20d4e342c71cf6b8184de91425e8c.
- ChartedSpace carries atlas and chart data in Mathlib/Geometry/Manifold/ChartedSpace.lean, blob7bfc282a369faf220cc2ee614640eb698d59a4d9.

I also read the three exact implementation owners: SignedSquareEndCorrection8054680ac3ccc76def148b1f6d0243188b4384af, OriginalCoefficientFiniteForestExcision18ea8341a9cd88fbfe2e7b60748fe0a1ab917dcc, and OriginalCylindricalForestClassConservation70f8f655cbe1759c9d83c4085255a0d39d9a1183. Their original source namespaces match the candidate recipes. The contraction instance has exactly one Bool parameter; the other four source declarations are the two local trace atlas/manifold pairs.

## Coverage and exact changes

The auditor has four reversible regions. Its five recipes now specify the actual declaration kind and exact logical source namespace. The selector still requires one actual owner-bound match; the private contraction additionally retains privacy and the one-Bool source shape. Nested generated helpers cannot replace the selected source declaration, and they remain covered by the unchanged exhaustive actual-origin enumeration.

The body printer requires the recipe's exact kind and extracts a complete definition value or theorem proof value accordingly. Closed-body checks, full proof printing, truncation rejection, type/body fingerprints, duplicate prevention, and total-body coverage remain. Named-private calls explicitly require definition, and the separate public-definition printer is unchanged.

The material JSON has only five kind-field insertions. Removing those fields restores every old byte. The required partition is unchanged:

| Material group | Definition values | Theorem proof values | Total |
|---|---:|---:|---:|
| Public definitions |19|0|19|
| Named-private definitions |10|0|10|
| Anonymous source instances |2|3|5|
| All material bodies |31|3|34|

Each validator has two reversible regions. Both reject a recipe whose class/kind pairing is incorrect and require each CONTRACT's actual-origin row to have that exact kind. Public and named-private bodies remain definition-only. Owner, privacy, type fingerprint, identity, completeness, duplicates, and all generated-state obligations remain checked. The number decoders, UInt64 treatment, actual strict invocation checks, source-plan checks, full public/actual-type equality, summaries, and recursive Std3 rules are byte-identical.

All four full-file forward and inverse comparisons pass. The auditor's exhaustive origin/recursive-axiom tail and all six output statements are byte-identical. Scope remains45 implementation owners,138 public heads,34 material bodies,20 generated-state obligations, and46 actual fresh roots including the auditor. The existing implementation inventory is unchanged; its four source-local instances plus the private contraction source declaration account for the same five material slots.

## Remaining boundary

This is a source/control review of an observed audit-kind failure. It is not compiled acceptance. The next actual run must select all five original instance declarations, emit all34 full values with complete actual-origin types, complete the fresh phase, and pass both revised validators. Original-contract semantic acceptance remains a separate review of that complete successful output. No broader graph, expanded inventory, archive download, optional fixture suite, or implementation edit was performed.
