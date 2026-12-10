# Independent propagated interior inverse-readback repair

Reviewed isolated OriginalNativeInteriorNeckWholeMark.lean change d73bd8d14439be254e2d7eff8a83bc3a7b9c429f → 3d8a5ddd0b099d35edae5e159dac0bc5cd90dd85.

This exactly propagates the independently reviewed boundary repair8cbc968f07f53bb5a435de523a9105ee14ef1cfa, replacing the change/rwa block by:

```lean
exact (congrArg (fun y : M ↦ y ∈ Vmark)
  (ψ.left_inv (hSource hz))).mp h
```

The existing hKV/hCoord hypothesis, actual chart-source certificate hSource hz and left-inverse equality are unchanged. Equality transport checks the two coercion presentations by definitional equality and avoids the rewrite matcher that failed in the boundary source at07ff.

I fetched the complete replacement and mechanically reversed only this proof block; the result is the complete prior file byte for byte. Thus both public propositions, all remaining proof bodies, imports and guards are identical. No analytic premise or conclusion changed.

Result: the bounded preventive delta passes independent source review. It is grounded in the observed boundary failure from07ff/run48616290822/job149401978279, not in a compiler run of this isolated helper. Compiler acceptance remains pending.
