# Owner boundary inverse-readback repair, second compiler iteration

Module: OriginalNativeBoundaryNeckWholeMark.lean.
Old blob: 8c8a770cc6dac5a75e461c2478db6cebb093e7c0.
Replacement: 8cbc968f07f53bb5a435de523a9105ee14ef1cfa.

Observed diagnostic: live completed compiler output from exact source 07ff7ebe3b0318dd1498ac86267acfbbee06a585, run 48616290822, job 149401978279. Line 99 still failed the left-inverse rewrite after the explicit change: the chart inverse and its underlying partial-equivalence coercions remained syntactically different to the rewrite matcher.

The two-line change/rwa block is replaced by an explicit equality transport:

```lean
exact (congrArg (fun y : M ↦ y ∈ Vmark)
  (ψ.left_inv (hSource hz))).mp hh
```

The left-inverse equation is unchanged, and the actual source-membership certificate is still hSource hz. Applying congrArg to membership gives the proposition equality needed to transport hh directly. This uses definitional equality when checking the equality's source proposition, rather than asking the rewrite tactic to locate a syntactic pattern under the two coercion presentations.

Only this proof-body block changes. The previous map-to-compact-chart conclusion, all theorem types, imports and axiom guards are byte-identical. No assumption, analytic estimate, selector, target label or conclusion is changed. The full terminal raw log has not yet been supplied; this receipt precisely binds the parent's live diagnostic.

This is an owner repair, pending independent review and compilation. The previous failed elaboration and its downstream sorryAx are not accepted evidence.
