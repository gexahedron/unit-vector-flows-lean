# Review supplement: upstream native-C1 strengthening

This supplements [equation-predecessor-8fe928fb.md](equation-predecessor-8fe928fb.md). The earlier review remains correct for its original pins; this supplement does not silently replace those pins.

**Verdict:** no mathematical blocker was identified in the updated adapter. No manuscript edit is recommended. This is source review only, with compilation and integrated acceptance pending.

Reviewer: `/root/paper_gap_audit`, 2026-12-09. I did not author the adapter.

## Exact new pins

- Upstream equation source: `05da16d29d15be9f2c6eaf62e405aadd1fa69b3c`.
- EquationNativeContinuity.lean blob: `cbbdb5be18a770d2f86701d0a8ab033bbbb36641`.
- Updated adapter commit: `1fbd72c1c54cf8e2f2048f29ab456cffef53d77d`.
- EquationPredecessor.lean blob: `a64b31d1b66bba66cfd05ae608486bc31c8e0946`.

The [JSON companion](equation-predecessor-05da16d2-supplement.json) records the unchanged interface blobs and review limits.

## Upstream change and exact projection

Compared with upstream `36b150cad95f67da2dd14a0b91942531d300764c`, HasLocalGaugeNativeC1 now begins with continuity of the actual equationJetBackground and continuity of the original offset, followed by its previous local-ball existential. That existential is byte-identical to the earlier version.

The producer adds its already supplied hBackground and hOffset proofs before constructing the same local-ball conclusion. Retained.lean, CompactSelection.lean and FramesNaturality.lean have exactly their previously reviewed blobs.

The adapter's only proof change is:

```lean
obtain ⟨ρ, hρ, N, hN, hbase, hregion, _hSmooth, _hC1, hnative⟩ := h.2.2
```

Since conjunction is associated to the right, h.2.2 is exactly the original native-ball existential. The adapter returns the same positive radius, neighborhood, source gauge, original-region clause and native-map continuity as before.

The stronger C0-only phase route does not need either newly retained continuity fact. Its argument from actual source probes and native C0 remains unchanged; no hFeatures premise is introduced.

## Same selected family, with a new source pin

All six public adapter statements, the compact/moving naturality transfers and the all-nine retained-family transfer code are unchanged. The final output still targets the upstream continuousRetainedPaperFrames value together with that value's own retained continuity certificate.

That selector is now interpreted in the exact new upstream source graph. Unchanged selector source bytes do not establish equality between old and new chosen witnesses, because the stronger predicate participates in the upstream existential construction. The updated adapter documentation correctly makes no such equality claim, and none is used in its proofs.

## Acceptance boundary

No compiler ran during this offline source review. The integration source and build receipts must be regenerated against the new immutable upstream pin, followed by checks of the adapter, full phase roots and exhaustive public-origin/recursive axiom audit. The original source review and phase-contract review retain their other acceptance limits.

This supplement certifies the fidelity of the source-level synchronization, not completed compiler or blueprint acceptance.
