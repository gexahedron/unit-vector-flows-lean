# FrozenGraphClassTransport: ninth-run proof repair

## Candidate and actual failure

Candidate **`d9acb678586c8c6155c86b3569febc1f5babafc2`** replaces executed source `c8ebce91003338a34881121c4f9cf76b8cde7f1e`. Machine/source/contract checks: `204fbbc41bf84274d3ed5d7e074c856cb737e329`.

The exact observed execution is source `b0a800abe6e1b2c3c1fd749360422e09edc43395`, run 48817534888 / job 150097177199, attempt 1. Complete owner packet `97fd7991408899682d2483a3c4a0989012c5926f` binds the full terminal raw SHA256 `3a7d4e3030ab851f842f769e84762df6ceb83ee1403b0f74844ed5ed682cc61e`. I read the complete owner block at raw lines 2490–2525 and the full executed source.

The owner reports isDefEq at 248:26, tactic execution at 231:24, and pending metavariables at 248:54, all at the existing 2,200,000-heartbeat limit. The first and last locations are the final lower-disc congruence call. No strict phase or audit was reached.

## Exact bounded repair

The only changes are two explicit ambient arguments inside the existing readback proof:

```lean
congrArg (PolygonClass.disc (X := TopCat.of Target) Labels false) hRel
```

and the analogous `true` call. Previously both omitted `X`. All surrounding homology equalities, map_disc applications, labels, relative classes and proof composition remain literal.

The lower call is the reported site. The upper call is the identical omitted-ambient pattern in the same proof; it is not represented as a separately emitted upper-disc error.

This targets ambient inference through the relative homology and labelled complex types. It neither unfolds the whole goal nor increases a resource limit. Runtime success remains to be established by the actual rerun.

## Defining-source support

I fetched the defining sources at the executed b0 commit:

- RelativeEvaluationCore `bd0bb2257d6534ed9ae069edb0be5d0c8f4d26ef`: PolygonClass's namespace declares the implicit ambient `X : TopCat`; `disc` maps the selected ordinary pair homology into `PolygonClass X L`.
- PolygonMapDisc `1d3d9b8a84ab9fd29fb6178e1c57fafb23ba9232`: `map_disc` uses that same ambient and ordinary-pair pushforward. Both surrounding applications in this proof already specify `X` and `Y` as `TopCat.of Target`.

I also read OriginalFrozenCoefficientLabels `7b5f474ae593177da8dc81b867f040f594eb62b5`, whose lower and upper coefficient-class readbacks already use the corresponding explicit-`X` congruence form, and ContinuationBubblePaperClassData `470b5c5f1cf9d9d20485f7a59e3097f08ae13e39`, which defines the same original side-specific frozen relative class. The supplied ambient parameter is already fixed by the theorem and labels; no new mathematical input is introduced.

## Preservation checks and limits

Exact whole-file forward and reverse substitutions pass. The source changes by 48 UTF-8 bytes, with no line-count change.

Against the exact I8 inventory, all **nine complete public headers**, **five private headers**, and **six complete material definitions** remain exact. The actual graph shear, outgoing-class definition, same original payload, node indices, labels and class interpretation are unchanged. Imports, variable blocks, options, printed axiom checks and all other bytes are preserved. The heartbeat limit remains 2,200,000.

Both Git blob identities and SHA256 values were recomputed. The candidate SHA256 is `96a7adb741b0e716d08a6da466bc136961c64e8536e1ac2569ccf69f29aff530`, 18,352 UTF-8 bytes. The candidate and machine record were fetched back exactly.

This is an uncompiled source candidate awaiting independent paired review and the next actual compiler run. It makes no acceptance claim, adds no assumptions or admissions, and changes no branch, workflow, manifest, audit gate or action status.
