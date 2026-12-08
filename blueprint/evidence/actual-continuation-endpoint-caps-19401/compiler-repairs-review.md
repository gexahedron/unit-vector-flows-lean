# Independent bounded review of compiler repairs

Date: 7 December 2026. Reviewer: the independent `contract_review` agent.

## First bounded repair review

Comparison baseline:
`3206b3f8197da84e581c58d167fa37143a792f84`.

The reviewer compared the four changed implementation files below
against that published source, inspected the relevant upstream clock,
slice-agreement and square-chain definitions, and rechecked the current
file hashes. The baseline hashes agree with the historical source
reviews in `source-review.md` and `area-contract-review.md`.

**Mathematical verdict: accepted.** These repairs do not weaken a
material conclusion, add a selected-data or parameter hypothesis,
change a physical map or cap, reselect any datum or weight, or narrow
the neck/relative-parameter range. The historical mathematical verdicts
carry over to these repaired versions, with the precise minor
generalization of two chain theorems described below.

This is a source review only. The build producer reports fresh strict
passes for `ActualChain`, `RelativeCaps`, and unchanged `RelativeSewn`.
Those reports are not independently authenticated executable or artifact
acceptance by this document. The remaining strict checks, both
contribution audits, and exact artifact/configuration/source binding
remain under the separate validation process. No graph status is
changed by this review.

### Exact compared hashes

All paths in this table are under `JainFirst/Pairwise/`.

| Source | Published baseline SHA256 | Reviewed repaired SHA256 |
| --- | --- | --- |
| `NativeContinuationEndpointActualChain.lean` | `a6c5e258aee832e366832fcde3c6d151c8e192fa791c7eaba890fa2a98873cab` | `1f658d81ff374e724c7e89a08584f49ba1724a22482daa239defe1587bd975e5` |
| `NativeContinuationEndpointRelativeCaps.lean` | `870dae808595047f5e081de0759c7c037b838a9e4dfc311a2f74cbbae8af11e1` | `fbce15eb46d9aef74ffbb6f23ceda8a86b7b072a64f60854d1297c8a09f996e4` |
| `NativeContinuationEndpointRelativeApplication.lean` | `ab61c7920acf1aff0066a52fb112391eeb70610824caab81ab333fc157810f98` | `0c324e212ad2188d3f0716f4cbc895d155e7fe256f11cdf6cb813a1b3a19200c` |
| `NativeContinuationEndpointActualAreaApplication.lean` | `9298fee27297fb8d24c8432755c99fa3cdb5a3c5fa9e246162f7644068a2eaec` | `15b86ab391208592e72cbad6d04fdd670a02bbd03906e9a73668560ff4290235` |

`NativeContinuationEndpointRelativeSewn.lean` is unchanged at
`c9ac7ae4f10413c51841f6a340a4889580ef2966f693df764dbbe43b7432999e`.

### ActualChain

The source adds `import all JainFirst.StripRelativeClassSquareCore` so
the existing square-chain definitions needed for the representation
proof can be unfolded. It does not modify any of those definitions or
replace a chain representation theorem.

It also omits the unused `[IsManifold I ∞ M]` section instance
from `polygonClass_eq_ofChains` and `polygonClass_boundary`. Their
conclusions are unchanged, and the same `SmoothCappedWindow`, smooth
ambient chain, labelled sides and full-path seam equations are used.
Removing an unused hypothesis makes these two theorems slightly more
general; it does not weaken the conclusion or add a new assumption.
All smoothness evidence carried by the capped-window record is retained.

### RelativeCaps

The two tail-clock statements now explicitly name
`NativeCylindricalSelectedComparison.movingBoundaryClock`. This is the
clock used by the original selected endpoint-cap consumer and its
`endClock` notation. The inspected interface clock has the same
explicit formula, and the selected-clock endpoint lemma gives zero
for the forward starting end and one for the reverse starting end.
Both round-trip tails still return to that same starting clock. No
neck threshold, direction, or parameter condition changes.

The source adds `import all JainFirst.Pairwise.ContinuationChartCaps`
and explicitly unfolds `ContinuationData.AgreesOnSlice` at each exact
tail. That definition is precisely the conjunction of literal
Hamiltonian agreement and literal full almost-complex
`tangentEndomorphism` agreement along the slice. The two components are
still supplied by the unchanged `translatedData_exact_tails` witness.
No scalar, planar-only or weaker endpoint agreement is substituted.

The two proof occurrences of `WB.outgoingProfile` and
`WB.incomingProfile` are parenthesized as projections of `(WB)`, where
the original local notation still expands to
`NativeCylindricalAdmissible.bufferedWindow W`. This changes notation
elaboration only and preserves the exact original buffered window and
lower track.

### RelativeApplication and ActualAreaApplication

Each file changes only its local `FixedLower` notation from

```lean
cobordismFixedBoundaryLower WB.outgoingProfile LowerFibre
```

to

```lean
cobordismFixedBoundaryLower (WB).outgoingProfile LowerFibre
```

The intended mathematical expression is unchanged: the fixed lower
brane uses the outgoing profile of the same buffered window and the
same original compact lower factor. No theorem binder, quantifier,
conclusion, physical-map equality, selected cap, allowance, or proof
application is otherwise edited in either file.

### Preserved original-contract disposition

The cap construction and the exact numerical area-correction
construction retain mathematical source acceptance. After all required
executable gates pass, the original endpoint-caps action remains
recommended Conditional on its preserved original fixed-boundary-collar
input, and the endpoint-area-bound action remains recommended
Conditional on its preserved original endpoint-caps input. Neither is
an unconditional selected-data node. All original statements and input
arrows remain unchanged.

The separate whole-strip class identification, invariant
`PolygonClass.areaEvaluation`, Maslov comparison and total-energy
obligations remain outside this contribution. No manuscript correction
is required by the inspected repairs.

The reviewer edited only this evidence document. The initial
mathematical reports remain historical records at their exact original
hashes. Further implementation changes require their own bounded
review; this acceptance applies only to the repaired hashes listed
above.
