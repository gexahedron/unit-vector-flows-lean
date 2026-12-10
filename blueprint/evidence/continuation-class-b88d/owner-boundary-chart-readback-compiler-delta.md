# Boundary neck whole-mark coercion repair

## Exact source and diagnostic

- Repository: gexahedron/unit-vector-flows-lean.
- Module: JainFirst/Unconditional/ContinuationLevelClass/OriginalNativeBoundaryNeckWholeMark.lean.
- Frozen source blob: 20dfc015381d3d17255c47e4aae25e90843201f2.
- Replacement source blob: 8c8a770cc6dac5a75e461c2478db6cebb093e7c0.
- Diagnostic source: parent-read live compiler output from run 48609328538, job 149377015137, exact head 92ddb586935cd4cd0b05a08ec44e80a5bcb5b068. The complete terminal raw log was not yet supplied when this receipt was written.

The primary error at old line 98 was a failed rewrite under different coerced representations of the same partial equivalence. The hypothesis read as membership of the inverse partial-equivalence application to a composed forward partial-equivalence map; the left-inverse theorem was stated using the chart and its inverse coercions.

## Sole source delta

Immediately after `have hh := hKcV (hCoord hz)`, insert:

```lean
  change ψ.symm (ψ (u z)) ∈ Vmark at hh
```

The existing `rwa [ψ.left_inv (hSource hz)] at hh` is unchanged.

This is an explicit definitional normalization of the hypothesis: function composition and the chart/partial-equivalence coercions denote the same forward and inverse functions. The existing actual source-membership certificate is still precisely `hSource hz`.

A mechanical check confirms that deleting this single added line reproduces the complete old source byte for byte. All public and private theorem propositions, proof arguments, imports, and guards are unchanged. No analytic input, compactness premise, image-control premise, selector, or target conclusion was added or weakened.

## Status

Owner proof-body repair and bounded source review only. Compilation of the replacement remains pending. Downstream `sorryAx` emitted because of the failed elaboration is not accepted build evidence.
