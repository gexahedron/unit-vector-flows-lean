# Geometry a3fb repair: compact disc-parent signed junction

Status: source-only compiler repair candidate; independent review and actual rerun are required.

## Binding

Module: JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalDiscParentSignedJunction.
Executed blob: 100bc63725c06739059c462356770cb0e50ffedb.
Replacement blob: 10c7551f036561c901093fab21abcb1112cdc3a6.
Replacement SHA256: ea831c0f35d4e5689dd54099a36c0e2495076e5e96c848a8495938e2a0128f99.
Replacement UTF8 bytes: 7706.

Executed source: a3fb77fa74f8debf7c4d2b6d035d280539d351a2.
Run/job: 48782896665 / 149975689697.
Complete diagnostic packet: bef461104d08b46b2823b25d91f816f6114dbb58, block0 (raw2337–2566).
Raw SHA256: 5db7cecbdb22754cf30211acf5624693a6e375415ee140b0f71bc5de0c618fee.
Machine source/change checks: 6209047ce31467bf9f657dab46e8eb4c009a0aec.

## Actual failure and minimal repair

I read the complete executed source and full owned diagnostic context. The two primary goals at source109/118 retain a width conditional at C.select(kappa(psi n)), while the existing nonzero hypothesis is indexed by (sel compose psi)n. The local definition is already sel := C.select compose kappa. The emitted unused-simp warnings at115/124 concern precisely the conditional proof whose index has not been exposed.

After the existing C.first or C.last rewrite, each final proof line is replaced by:

```lean
    dsimp only [sel,Function.comp_apply] at hn ⊢
    simp only [actualPackedBoundaryWidth,ite_eq_right hn]
```

This normalizes the same selected index in both the nonzero hypothesis and goal. The existing eventual scale-nonzero hypotheses then select the original absolute-value branch. The same pointwise equality transports each already-proved endpoint ratio. No division cancellation, extra positivity premise, rate, selector, limit or readout is introduced.

## Defining source checks

Both primaries were fetched at the executed source:
- BoundaryNeckBypassPackedAnchor.lean, blob8d218b8310e94ae7c6b6924ac20bf61584c37309: actualPackedBoundaryWidth r n is if r n=0 then1 else abs(r n). Its existing ratio theorem uses the same ite_eq_right nonzero simplification.
- CompactBubbleOriginalRootOccupiedSignedData.lean, blob1e16f07b5236b20de684255be3405e4c76a7c61e: the retained first and last fields are exactly width0=epsilon compose select and width(last)=rho compose select.

## Preservation

The replacement was saved and fetched back exactly. Applying the two identical replacement blocks reproduces the new file; reversing them reproduces the complete executed file byte-for-byte. The sole complete public theorem header is unchanged, SHA256 b9df8bd8e3e67baa8c4e0ee97ba5f24ea99b6c12af08e5fc3e789f685c3441e9. All imports, section declarations, options, guards, axiom-print text and every other source byte are unchanged. There are no material definitions or new declarations in this module.

The failed run did not enter the strict phase. This note claims no compiler acceptance, heartbeat increase, linter suppression, admission, ref/workflow change, inventory publication, or action closure.
