# Compact finite-forest excision: first actual compile repair

Status: source-only candidate, pending independent review and subsequent compilation.

- Executed source: `43c04fe8123b1d52782b41f21e030447b29c6ca7` at `24dc2bc8595664d8b47c0912dedc7cabe0395ac6`.
- Candidate: `da2983ff780ec965e86942fcdf33f4bce7410b87`; SHA256 `c8e522c70e8368d086fd8f5b245534a453369def23d8178f05cb8af4e505d404`; 7628 UTF-8 bytes, 151 physical lines (152 split-LF entries).
- Actual run/job: 48847050555 / 150202207852. Complete diagnostic packet `3489d825a722ccf6a7fe3af0ea428104834ef70d`, raw SHA256 `2549b1f8b1dd37bcb2d52000f325d1f5d364c91a7b560923db01cc942f07793f`.
- Exact substitution/inverse and source-binding machine: `295e3efc4eaad64d719387c3396f9d391bf3cd81`.

## Actual errors and bounded repair

The two failed range equalities (old lines 88 and 91) tried to identify the coercion of an opaque bundled smooth-embedding constructor by definitional reduction. The candidate instead uses the pinned public `SmoothEmbedding.coe_ofIsSmoothEmbedding` equation and the literal `BraneData.support` definition. Both equalities still assert that the same chosen brane embedding has range equal to the original lower or upper label; their existing witnesses `hrL` and `hrU` are unchanged.

The refinement error (old line 131) supplied a selector where the theorem requires its explicit actual-packing argument. The candidate calls `CompactActualForestPacking.ParentExteriorJunctions.refine A` twice, passing the same original `hParent`, selectors `extra` and `η`, and the same strictness proofs. The returned clock remains `commonClock ∘ extra ∘ η`.

## Exact primary evidence

- Actual repository `JainFirst/NativeInterface/V2/Data.lean`, blob `892debbd5d2d239c59f8b0adb28b7dbc04dc31dc`: `BraneData.support b := range b.embedding`.
- Actual repository `JainFirst/Unconditional/ContinuationRemovable/CompactRemovedLevelsPaper.lean`, blob `9a0a9c5968ac70e50780f1cefd688540162fffd2`: the existing brane certificate returns precisely that support equality.
- Pinned TauCeti `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, `TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean`, blob `04571d35cba8bc9f993177653ebe555aba0345e6`: public `coe_ofIsSmoothEmbedding` gives the exact underlying function.
- Actual repository `JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalParentJunctionCertificate.lean`, blob `bde6faa225dce3fcef67d0ce5a16b45c68352f23`: `A` is an explicit parameter before the certificate and selector in `ParentExteriorJunctions.refine`.

## Preserved contract and checks

The one complete public theorem header is byte-identical (SHA256 `99683ebe4e65b34c2b6a294cb393497af89782eec0895ac3fb640084444b6de7`). The module prefix, imports, options, variables, namespace, final axiom guard, and every source byte outside the three recorded proof regions are unchanged. There are no public material definitions or authored private declarations in this owner. The same actual extraction, complete cut-state conclusion, original maps, forest, labels, clocks, and quantifiers remain. No assumption or desired conservation state was added.

All three replacements are unique. Applying their exact inverses reconstructs the executed file byte-for-byte. The uploaded candidate and machine were read back exactly. No branch, workflow, source-control gate, active blueprint, or action status was changed. This receipt does not assert successful typechecking.
