# Independent review of explicit native reference binders

Reviewer: `/root/claims_audit`, 2026-12-10. The reviewer did not author or
edit the Native repair. Result: **PASS as a source-preserving binder repair**.
Compilation and final exported-contract acceptance remain pending.

## Exact source and diagnostic binding

Reviewed `Native.lean` SHA256:

- Before: `87ece5055c45536cc95e690bd3b3370d1299f06e9ebdf18fe876ce369059d35d`.
- After: `6426896c363cc9e0f0369b8c3c47f058b0cebab5aa84128ae5332319c0a378ea`.

The reviewer independently read the complete finalized job log for run
`48477092044`, job `148915219460`, and verified the preserved local bytes:
91,310 bytes, SHA256
`9c53068fb674ef440512b7eba869127149c8eec972165ac47bb1bca3ed3bbeb1`.
Its source head is `329f1f82f3eaee52fc2dd83aa37ac1809e291787`.
The result types elaborate, but the proof bodies report ten unavailable `C`
identifiers. Later errors give `q` and `R` partial-equivalence types instead
of sequence types. The fresh audit was not reached.

## Reviewed repair

The repair removes the shared geometric `variable` block and its five
`include` commands, and places the same telescope directly on each of the
five theorem declarations. Its explicit argument order is:

`S, β, hβ, hCompact, hInterior, ℓ, C, hSource, hGraph, u, a₀, hCentre, hNorm`.

A mechanical comparison confirmed that all five copied telescopes equal the
former shared block modulo whitespace. After removing those copies and the
former shared/include scaffolding, the complete remaining source matches
modulo whitespace. In particular, all five theorem names, sequence inputs,
conclusions, proof bodies and existing explicit model annotations are
unchanged.

This uses the explicit-binder form already accepted for ReferenceIntegral's
geometric theorems. It makes the supplied chart a declaration binder in each
proof and fixes the API order directly. Lean 4.36's
`Lean/Elab/MutualDef.lean`, `withHeaderSecVars`, restricts theorem proof
contexts using header variables and the include closure. The precise reason
for the prior loss of `C` has not been established; this review does not
claim a confirmed compiler root cause or a successful new compile.

## Call-order and mathematical review

The reviewer compared every cross-call with its source declaration:

- The centre call matches `reference_phase_centre`'s shorter telescope.
- The integral derivative call matches `reference_phase_hasDerivAt`'s full
  geometric telescope.
- The generic phase-return call passes the original domain, openness,
  phase, continuity, reference map, membership, zero value and derivative,
  followed by the supplied sequence and convergence proof.
- Both signed-neck wrappers pass the complete explicit reference telescope
  to `exists_reference_small_returns`, then the original end profiles to
  the correctly signed Core theorem. Their implicit domain and phase remain
  determined by the same root certificate.
- Both native consumers pass that same telescope to their signed wrapper,
  followed by the original map sequence, centres, signed divergence and
  `hEnd.values`. The original central reading is returned unchanged.

No additional positional reordering is indicated. No geometric premise,
phase, chart, reference, sign, limit, eventual quantifier or witness is added,
removed or replaced. This approves rerunning the unchanged nine-root fresh
gate; it supplies no proof credit by itself.
