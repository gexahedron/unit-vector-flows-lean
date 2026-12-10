# Source repair: OriginalContinuity joint composition inference

Status: minimum source candidate prepared and source-contract reviewed; not yet compiled. No branch or ref was modified.

## Exact source and observed failure

- File: JainFirst/Unconditional/ContinuationCoherentCorrections/OriginalContinuity.lean.
- Intended repair base: peer repair commit 35b414ab62d0cba0c3709c3c2eff68c0560013e2.
- Original Git blob: 224cedc828588f470159e0dc66cab76d7e46bfc3.
- Original bytes/SHA-256: 7,019 UTF-8 bytes; e770d3a237c4e8047d9b88c5ef87e5f7f97757a2683d9674bd67a3f03b354ff3.
- Candidate Git blob: 1ba687a4b0b5cb491d5523305073ffaa3db32405.
- Candidate bytes/SHA-256: 7,124 UTF-8 bytes; ff8f6db96f0f2fd5432b4a28a19ad8f1fb1cae84c1f01a008416f2d48f4137ee.

I independently fetched the complete fourth-run log, Git blob 47d61ed583384acf6b7211e40815f81728ce99a6, and verified its 208,758 UTF-8 bytes and SHA-256 212b0a69cb4999c13a6685a28f4eff19fac5bb123fa9a656edecfe2fb76c21dc.

The observed error at line 100 states that hParameter.continuousAt proves continuity of the joint map q -> (j q.1, q.2), while the inferred inner map expects Prod.mk (j p0) at x0. This is the same overconstrained composition inference pattern as the preceding RegionalContinuity failure. It is now compiler-observed even though this occurrence uses exact with an expected joint target.

## Complete change

The original line occurs exactly once. The candidate is the full original byte string after this sole replacement:

```diff
-  exact hEquation.comp hParameter.continuousAt
+  exact ContinuousAt.comp
+    (f := fun q : P × StripW1p δ (W a).planes 4 ↦ (j q.1, q.2))
+    (x := (p₀, x₀)) hEquation hParameter.continuousAt
```

No other byte is changed.

## Mathematical and API check

The existing local hEquation is continuity of the pulled original equation at the product point (j p0, x0). The existing hParameter is continuity of the exact map from P times the original base weighted source to G.neighborhood times that same source.

The candidate fixes ContinuousAt.comp's existing implicit inner-map argument f to precisely that hParameter map, and its implicit base point x to (p0, x0). The image of this point is definitionally (j p0, x0), so the existing hEquation has the required outer-map premise.

At locked mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, ContinuousAt.comp has these actual f and x binders, with outer premise ContinuousAt g (f x) and inner premise ContinuousAt f x. These same named binders are used by the source-identical Regional repair that the fourth log now reports as compiled.

The existing x0 remains the inverse-gauged value of the same supplied state at p0. The resulting composite retains the full joint P-times-source target required by continuousAt_sourceGauge_zero. It does not specialize the parameter to a fibre, assume continuity of the state family, or replace the regional hypothesis with a smaller source ball.

All public declarations, assumptions, original family and gauge, state, region, weight, derivative/inverse data, thresholds, phase clauses and the later global continuity theorem are unchanged. Imports, compiler options, linter settings and resource limits are unchanged.

## Acceptance boundary

This candidate repairs elaboration of an already intended joint composition; it is not a new analytic assumption or a paper modification. An independent reviewer should check the exact source delta before incorporation. Actual strict compilation, the complete downstream audit and original-contract acceptance remain pending. The failed fourth run is not rebound to the candidate.
