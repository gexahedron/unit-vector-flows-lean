# Independent audit-source review: homotopy end-breaking preglue

Date: 2026-12-10  
Reviewer: paper_gap_audit subagent (independent of the Audit.lean author)  
Scope: the audit implementation and its original-contract readback, not a compiler or artifact acceptance report.

## Decision

**PASS for audit-source design.** The one identified contract-readback omission was repaired and independently verified. Fresh strict Lean elaboration, execution of this audit, and independent review of its actual successful output remain required. This note does not promote the blueprint action or assert that a proof build has passed.

## Exact reviewed sources

| File | Git blob | SHA256 |
| --- | --- | --- |
| Generic.lean | `4e930f5ade139f17b410620cbd913af18e2f2695` | `3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488` |
| Main.lean | `36590942acdf16555f4be4df6adca19c581719b5` | `7fc3603fcca49067d630dffaca253cbf3baeafa97f32a0f13370b7175e01a356` |
| Audit.lean, revised | `e12dc1e7d99c223b777b22d0295d949c965ab305` | `08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909` |

All three files belong under `JainFirst/Unconditional/HomotopyEndBreakingPreglue/`.
Main was read from saved source commit `9a9538f0d77430050470b4553e1ccd0a0d07c304`.
The revised audit is identified by its immutable blob; its later integration commit is not assumed here.
Content hashes were recomputed over exact UTF-8 bytes with an independently exercised SHA256 implementation, including the standard `abc` test vector.

This reviewer authored Generic.lean and therefore is not an independent mathematical reviewer of that implementation. The present independent decision concerns the audit authored by the separate coordination_review subagent. The separate original-contract reviewer must retain responsibility for mathematical implementation acceptance.

## Checks and findings

1. **Actual module origins.** The audit explicitly owns exactly Generic and Main, requires both direct public imports and direct import-all imports, and enumerates every environment declaration whose actual module index identifies either owned origin. Enumeration is not restricted to declaration-name prefixes. Private and compiler-generated declarations are included.

2. **Required public inventory.** The audit fixes 21 required exported declarations with exact originating modules and declaration kinds. These cover the two tail contracts, their constructors and six proof projections, the four generic pregluing theorems, the two actual-track identities, the constructed original coordinates, both actual-tail theorems, and the final proposition and theorem. Missing, private, duplicate or wrong-origin heads cause failure.

3. **Recursive logical assumptions.** Every actual-origin declaration is passed to the recursive axiom collector. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. An unexpected recursive axiom, including `sorryAx`, makes the audit fail.

4. **Full types and definition bodies.** The audit rejects open elaborated types and definition bodies, emits every exported type and every definition body, including private definitions, and rejects truncated pretty-printer output. It additionally emits lossless raw expression DAGs and full universe/name/binder metadata. Theorem proof bodies are checked by Lean and their recursive axioms are collected; this audit does not claim to serialize every theorem proof body.

5. **Original formula and target readback.** The revised inherited inventory contains nine heads. Four literal raw/map definitions and four complete certificate constructors must come from the original `ContinuationBreakingPreglue.Main`. The two-sign `BreakingPreglues` definition must come from `ContinuationBreakingPreglue.ClassesMoving`. Their complete types, and definition bodies where applicable, are emitted with recursive axiom checks. This exposes the original full quantification over matched native pairs and the original threshold quantifier, as well as the entire physical certificate and literal maps.

6. **Streaming expression serializer.** The serializer from the pinned `ContinuationBreakingValueUniqueness/Audit.lean` at baseline `12c328d9fde7d002071c04dbacc8672493899ad8` was compared with this one. The 6,167-character serializer region is identical after only the local function-name and output-marker renaming. It handles every Expr constructor, emits children before parents, and keeps Expr objects in the pointer map so pointer addresses cannot be reused while memoized. The unsafe pointer operation is confined to this diagnostic audit; neither mathematical implementation file introduces unsafe declarations.

## Requested repair and verification

The first audit blob, `3a1b0933db8b46c2e1a7afb03bb665728dd32873`, emitted eight inherited formula/certificate heads but omitted the body of `BreakingPreglues`, which the terminal paper proposition references. The source proposition itself was faithful, but standalone evidence would otherwise leave its two-sign native-pair quantifiers implicit.

The revised blob adds that definition as the ninth inherited head, checks the fixed inherited count, and uses its correct ClassesMoving origin while retaining Main for the other eight. An exact common-prefix/common-suffix comparison confirms that these are the only changes from the first audit. The mathematical implementation is unchanged.

## Remaining acceptance boundary

No compiler diagnostic or successful executed audit output was available to this reviewer when this note was written. Actual generated declaration counts, proof-projection declaration kinds, imported API compatibility, and artifact completeness must still be confirmed by the fresh build and its independent output review. Cache qualification and source review alone do not satisfy that boundary.
