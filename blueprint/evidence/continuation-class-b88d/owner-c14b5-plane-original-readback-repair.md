# Owner repair: OriginalPackedPlaneProbeLimit after the c14b build

Source path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalPackedPlaneProbeLimit.lean`.

Before: 511043ee8bcdc6ca5113fd7edbb8a755683f91ff.
After: e0a67c0e3db7f598866a484e8dbd3324b7cdbfde.

The source-bound terminal compiler packet is 1175c33e24dbd0ca8ebf46e0391a39e07c17dac1. It records source c14b5cb88e66a8e716a5aa59026f47dcf411003c, tree 7fdedeeccb2d5945eeb2a200e8d7b542621460a7, run 48645043693/job 149504702842, attempt 1, conclusion failure. The complete module block is raw lines 1521–1539; its only primary error is source 288:2. The later guard failure is the resulting sorryAx cascade, not a separate accepted axiom result. This run had no fresh strict-driver commands and no owned-audit records.

The compiler reports that the existing final simplification leaves:
`stripMap (u (P'.subsequence (τ n))).map (L (probe n)) ∈ U`,
while the goal is still a preimage-membership expression using
`P.subsequence (sel (τ n))`.

The repair changes only that final proof block:

```lean
  change stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)) ∈ U
  have hSubsequence : P'.subsequence (τ n) = P.subsequence (sel (τ n)) := rfl
  simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,hSource,hSubsequence] using hValue
```

The refined packing was already defined locally as `P.refineOriginal sel hSel`. I read the defining `PhysicalAffinePacking.refineOriginal` source in `FrozenPayloadGapRebaseAppend.lean`: its subsequence field is literally `P.subsequence ∘ sel`. The new equality therefore records the existing original clock; it does not choose or change any indices. The first line only unfolds set-preimage membership.

A complete reverse-block comparison recovers the previous source exactly. Both public theorem statements and all guard text are byte-identical. There is no change to imports, assumptions, constants, full annulus control, cut quantifiers, or the target endpoint.

This is an owner source repair awaiting independent review and the next executable build. It does not assert compilation or fresh-audit acceptance.
