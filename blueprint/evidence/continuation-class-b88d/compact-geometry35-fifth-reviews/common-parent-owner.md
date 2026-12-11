# Compact common-parent junction — bounded compiler repair

Status: source-level owner check passed; independent review and fresh compilation remain required.

## Executed failure and candidate

Executed source commit: `18428592dce8e745d7cc82f223380221c4226058`; run 48787739398, job 149992392213. Complete primary diagnostic packet: `2455f1b3e06c72d5ce38e641c94ab0a7ddd75ce4`, CommonParent block raw lines 2393–2474. The normal build failed before any strict driver invocation.

Module: `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCommonParentJunction`.

| Source | Git blob | UTF-8 SHA256 | Bytes / split lines |
| --- | --- | --- | --- |
| Executed | 65f469989eb02379d2c4f74a7660b7cffd55dde4 | 06f38b11cc8ec3a054f58bd68e8560a41f560b59aeff5a5cf698050d40d415c4 | 12996 / 228 |
| Candidate | 0984c256ce628cf34b7006e8f272fe775ea8484d | 30a85b1c5580d86a749e367726cae6a528b10a41a91e676ad8be4bf4697c858d | 13012 / 228 |

Machine check: `cd7f358dee6a5ffc7086277134809e7514d9d0ed`.

## Exact repair

At the four actual reported proof sites, lines 151, 174, 190 and 206, insert only the local identifier `Aψ` into the existing exterior-membership simplification list:

```lean
-- before
(by simpa only [hChild,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)

-- after
(by simpa only [hChild,Aψ,CompactActualForestPacking.refineOriginal,
            PhysicalAffinePacking.refineOriginal,Function.comp_apply] using hOutside)
```

There are exactly four replacements. Applying precisely this replacement to the full executed file gives the candidate, and reversing it gives the complete original file. The candidate blob was fetched back and its full text matches.

## Why this addresses the actual goals

The source already defines `Aψ := A.refineOriginal ψ hψ`. Each emitted error shows that the original exterior hypothesis simplifies to the clock `ψ (ν (τ n))`, whereas the expected expression still displays `Aψ.packing.center` and `Aψ.packing.scale` at `ν (τ n)`.

The existing simp-only list names the two global refinement definitions, but it does not unfold the local `Aψ` let. Adding that let exposes the same retained packing. The already present global refinement definitions and `Function.comp_apply` then reduce its center and scale to exactly the original clock. The three plane-exterior branches and the signed rectangle branch use the same definitional readback.

I read the exact defining sources at the executed commit:

- `JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalPackingRefinement.lean`, blob `f7ec3db38deb81435a189c06f169347abc8a186a`: the actual packing field is the original packing refined along the supplied strict selector; payload and retained certificates use that same selector and W.
- `JainFirst/Unconditional/ContinuationBubbles/FrozenPayloadGapRebaseAppend.lean`, blob `bd43cb50d777cd3708105cdd2a91c2da53c9069f`: `PhysicalAffinePacking.refineOriginal` composes subsequence, center and scale with the supplied selector and retains the original map, domain and attachment.

No forest, payload, map, point, selector or limit is chosen or replaced by this correction. The all-direct-child nearest hypotheses and all later strict-probe quantifiers remain literal.

## Contract and control preservation

The module has one public theorem and no public material definition or authored private declaration. Its full public theorem header is identical to both the executed source and the effective inventory, with SHA256:

`f046598f5716031279fcf10c8d2b0a37234ab761a8dbf79d9408ec3bb74068d3`.

The complete module prefix, imports, options and axiom guard are byte-identical. The only changed bytes are the four proof-local `Aψ,` insertions. There are no new assumptions, weaker conclusions, linter suppressions, heartbeat changes or new dependencies.

This immutable source candidate does not modify any branch, workflow, executing source tree or blueprint status. The complete action remains Open. No compiler acceptance is claimed.
