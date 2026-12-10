# Independent review of the trace migrations and revised comparison audit

**Result: PASS for the root-written source migrations and audit/parser design, with the qualifications below. No compiler acceptance is claimed.**

Reviewer: witness_geometry. Date: 2026-12-10. Action: continuation-maps--breaking-sliced-inverse (#213).

This review covers the root-written changes at trace commit **67c12e3c425ae48284f389fa0f2c447f370602e1** and revised-audit commit **7c1b558f67f3951da82282a8acae5f15a43f1d24**. It independently checks the migration deltas, their intended theorem contracts, and the revised five-owner inventory/checker/parser. The reviewer authored the historical recovery/trace and cutoff candidates. Accordingly, this is an independent review of the root's subsequent migrations and audit assembly, not a replacement for evidence_review's independent mathematical reviews of those original candidates.

## Immutable inputs

All eight files were fetched at the immutable references linked below, read in full within this review, and independently hashed. Native copies match the public bytes. The five implementation files remain research candidates.

| Input | Bytes | SHA-256 |
|---|---:|---|
| [Growing overlap](https://github.com/gexahedron/unit-vector-flows-lean/blob/dc8fb221a7765de77eec13ad3add5f4340da2fac/docs/research/continuation-readout-retention-6e96/growing-overlap-lexical-repair-candidate/JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryGrowingOverlap.lean) | 15447 | `eb6c2f025145de6ea5c1b3e4ab63949982f801f609008a5d9bab77631ef599eb` |
| [Ordinary half-strip](https://github.com/gexahedron/unit-vector-flows-lean/blob/bbe0b97750423e88a60dad264ec502c2fdb31124/docs/research/continuation-readout-retention-6e96/ordinary-halfstrip-candidate/JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryHalfStrip.lean) | 9691 | `4287ed88092a1357582a10db68f595236090ea77e75ca33465426307c17a5bec` |
| [Recovery with trace](https://github.com/gexahedron/unit-vector-flows-lean/blob/67c12e3c425ae48284f389fa0f2c447f370602e1/docs/research/continuation-readout-retention-6e96/ordinary-trace-elaboration-candidate/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryRecoveryTrace.lean) | 9436 | `f3b71113f84065fb34a268ff843c7fa80b3227939225de06792e1d20cc7405d8` |
| [Actual half-strip trace](https://github.com/gexahedron/unit-vector-flows-lean/blob/67c12e3c425ae48284f389fa0f2c447f370602e1/docs/research/continuation-readout-retention-6e96/ordinary-trace-elaboration-candidate/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripTrace.lean) | 19872 | `da023d99f678bbf25b06844a4329382b354fb413ba44c44e9ad1b2d5f81897de` |
| [Exact central cutoffs](https://github.com/gexahedron/unit-vector-flows-lean/blob/b80a6578a4986a109c76c0869688c60faa1c0a99/docs/research/continuation-readout-retention-6e96/exact-central-cutoffs-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/ExactCentralCutoffs.lean) | 25863 | `4055ba21906d211a76436ddf7995ace957fb74a784f4972c0d08a4f90cf7e83c` |
| [Lean audit](https://github.com/gexahedron/unit-vector-flows-lean/blob/7c1b558f67f3951da82282a8acae5f15a43f1d24/docs/research/continuation-readout-retention-6e96/ordinary-comparison-revised-audit-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/OrdinaryComparisonAudit.lean) | 30111 | `2213cc5811f1267393bf17070fae7dcb03d2ebee20e18868436ccf20db6fe818` |
| [Record parser](https://github.com/gexahedron/unit-vector-flows-lean/blob/7c1b558f67f3951da82282a8acae5f15a43f1d24/docs/research/continuation-readout-retention-6e96/ordinary-comparison-revised-audit-candidate/verify_ordinary_comparison_audit_records.py) | 19137 | `c5f9bec7134176c2d12344e39503a5b20be5fb9639f61d9f597fdce51b765e2e` |
| [Contribution manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/7c1b558f67f3951da82282a8acae5f15a43f1d24/docs/research/continuation-readout-retention-6e96/ordinary-comparison-revised-audit-candidate/ci/lean/contributions/continuation-ordinary-comparison-20261210-6e96.json) | 661 | `f863b8ddf6a42f6a000e9920470eb709983f27eb92a427c5f60cbcced96d18df` |

The manifest contains precisely the five implementation owners plus the single OrdinaryComparisonAudit root, and only the original claimed action. It does not include an activation workflow.

Predecessors used for exact comparison:

- Original RecoveryTrace: commit 0d195524f2e50f001d78406acbc2d302174bdaa8, SHA-256 8029785720208ec0c47cbbb7da8b90f4f091df2afa01c010fae84a5aed6c57e0.
- Original HalfStripTrace: preserved at immutable 90057b6ce0d23d8a429d42749880642cd1bb81d7 under ordinary-halfstrip-trace-candidate, SHA-256 fb88c4177f5e35ba7637a2a70d170f2285d34371d36bbf3c4ef5894c0de8c699.
- The actual migration precedent is production NativeContinuationPreglueOrdinarySpliceRecovery at 9b8af9a39eb3d20359573ffb1cba3d1c86d5a17d, SHA-256 b831b36b0e2e2cf5f5f7a1fd91cf19b297efcd06666b08d3065cf1b1fa98e19a. This review reads those exact source conversions; the precedent's compilation does not compile its migrated callers.
- Previous comparison audit at dcaca240 under ordinary-comparison-audit-candidate: SHA-256 feeb64e643e82e74a049ce88db93c500a9bde58bcc3714466600257529b5203a.
- Previous ordinary-splice record parser: SHA-256 534e80a695780434ef6fd9a095f25e2a103279e0db51d73294468a3a2a947680.

## Trace migrations

Applying only the independently enumerated substitutions to each complete predecessor reproduces every byte of the respective migrated source.

RecoveryTrace changes the ambient variable command to the literal original sphere-product model, manifold and two-form; qualifies the intended Floer strip predicates; explicitly changes both the existing membership hypothesis and the translated goal to their interval forms; spells out the same compact feature in the application of the retained global-zero certificate; and specializes the original compact-tube pullback at the actual translated point and same recovery value before composing equalities. The pullback orientation agrees with the actual tube readback. Imports, options, all other proofs and the witness construction remain unchanged.

HalfStripTrace expands the ambient ordinary/continuation/coordinate/brane model aliases and qualifies Floer.Strip, Floer.ContinuationStrip and the intended strip predicates. Its remaining proof bytes are unchanged. In particular, it still uses the full original collars for the actual boundary branes and preserves the explicit positive subtraction/addition normalization.

These are faithful repairs of the intended source contracts. Since the earlier sources were uncompiled and contained ambiguous or problematic elaboration spellings, this report does not assert equality of two previously elaborated Lean types.

## Same-witness and hypothesis checks

The recovery constructor obtains rho, U and Q once, together with openness, compact-feature containment, smoothness, global zero and global recovery. The regional estimate and production ReverseTrace application use that literal Q, original C.frame, C.tube and C.compactTube_eq. The one epsilon is min(rho/2, epsilon0), so both complete boundary edges share the same ambient smallness radius. C.tube.radius is unchanged. No equality between independently selected weak and strong Classical.choose witnesses is asserted.

Each signed half-strip theorem obtains that stronger tuple once and returns all its certificates. The actual ambient bound has one rate strictly above the original delta and one constant before the eventual neck length. The boundary conclusions use C.planes at exactly s+R and s-R. Brane membership comes from the full NegativeExactCollar or PositiveExactCollar and actual preglue boundary facts; no width-one splice identity is extrapolated to a whole half-strip. This is a pointwise trace result, not an assertion that equal brane supports identify arbitrary tangent frames.

No proof-only section-hypothesis loss was found in the five source owners:

- In the growing-overlap and half-strip estimates, hgood, hRate and hcol are declaration-local arguments. The component/coordinate data occur in the displayed types.
- RecoveryTrace has declaration-local C and no ambient proof hypothesis used only in its proof. Its graph, axes, original strip, weight and feature data occur in the intended contract or dependent argument types.
- Both HalfStripTrace declarations explicitly bind T, C, hRate and hcol; their continuation, ordinary component, brane and weight indices remain attached.
- The cutoff owner has declaration-local scalar/function assumptions and no ambient proof-hypothesis telescope to retain.

This is a source-level telescope check. The new exact-source gate must still inspect the actual rendered exported types, including all generated implicit parameters.

## Five-owner inventory

The following counts were independently derived from the literal implementation commands and compared with the Lean tables, source-inventory JSON, parser inventory and manifest. They are source-written counts, not predictions of generated declarations.

| Owner | Public theorems | Public definitions | Explicit private helpers | Required definition bodies |
|---|---:|---:|---:|---:|
| AmbientOrdinaryGrowingOverlap | 2 | 0 | 3 | 0 |
| AmbientOrdinaryHalfStrip | 2 | 0 | 2 | 0 |
| NativeContinuationPreglueOrdinaryRecoveryTrace | 1 | 0 | 0 | 0 |
| NativeContinuationPreglueOrdinaryHalfStripTrace | 2 | 0 | 1 | 0 |
| ExactCentralCutoffs | 38 | 6 | 6 | 6 |
| Total | 45 | 6 | 12 | 6 |

All names, declaration kinds and exact owner mappings agree, including the private user names. The six body contracts are the actual negative and reflected positive weight/ordinary-guard/central-guard definitions. RecoveryTrace's anonymous Fact instance and HalfStripTrace's anonymous Fact and named proper-space instance are not miscounted as private helper theorems: the exhaustive actual-origin traversal must cover their actual declarations and any generated declarations.

Each owner has a direct public import and a direct import-all in the audit. The revised scope replaces the redundant GrowingBoundary owner with the actual HalfStripTrace owner. No owner or required contract is silently dropped from the revised five-owner scope.

## Checker and parser preservation

The Lean audit suffix from let kindOf through EOF is byte-identical to the reviewed predecessor. Its SHA-256 is **1370eab2f73ce9de5942f11b4b6e3abe2fb106687efa3551db1627f533335ad1**.

The complete parser verification/main suffix from def verify through EOF is byte-identical to the 534e predecessor. Its SHA-256 is **b66e537d4c14549c58d0a8482baf16d51926b863d35dc5688ba87b4a0e1c72b8**.

The retained Lean checks use actual module origins, require exact public/private contract ownership and kinds, inspect stored theorem/definition/opaque bodies, reject open expressions, unsafe or partial declarations and new axioms, recursively restrict axioms to propext/Classical.choice/Quot.sound, and render complete required types and definition bodies. Private helper resolution is constrained to the correct actual owner and exact private user name. The inventory does not rely on a guessed number of generated declarations.

The parser still pins the complete audit source hash, reconciles all printed contracts and bodies against the inventory and actual-origin rows, checks ownership/kinds/fingerprints/flags/axiom sets, rejects truncated renderings and duplicates, and recomputes per-owner and total counters. Structure-related record handling remains unchanged and requires an empty structure inventory here. No safety or receipt condition was relaxed.

Bounded Python checks parsed the complete parser, evaluated its source inventory, reconciled the complete names/kinds/owners/body list against the independently extracted commands, and confirmed that an empty log is rejected. No synthetic passing log or actual audit-acceptance claim was produced.

## Remaining acceptance boundary

No Lean, Lake, cache, compiler, production file, contribution activation, workflow or controller was changed or executed for this review. The six-root exact-source build, fresh import replay, exhaustive emitted audit, immutable receipt binding and independent review of actual rendered contracts remain required. In particular, this report does not turn an unchanged ancestor's source review into successful elaboration.

No concrete mathematical or source-design defect was found in the reviewed root changes. The full action remains open: these sources provide same-witness regional comparison and traces, together with auxiliary cutoff geometry; they do not themselves supply the completed gluing inverse or close the breaking theorem.
