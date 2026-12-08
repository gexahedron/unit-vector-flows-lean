# Independent bounded review of the last two compiler repairs

Date: 7 December 2026. Reviewer: the independent `contract_review` agent.

## Mathematical verdict

**Accepted.** The two frozen repairs below preserve the original
mathematical constructions, theorem statements, hypotheses, selected
witnesses, physical maps, labels, cuts, parameter ranges, and quantifier
order. They introduce no weakened conclusion or additional geometric
premise. The accepted mathematical dispositions from the previous
source reviews continue to apply.

After the separate strict compiler, exhaustive audit, and exact
source/artifact evidence gates pass, endpoint-caps remains recommended
**Conditional** on its original fixed-boundary-collar input, and
endpoint-area-bound remains recommended **Conditional** on its original
endpoint-caps input. All original statements and prerequisite arrows
remain unchanged.

This document is a bounded mathematical source review. It does not
claim completion of the queued strict retries, either audit execution,
or artifact acceptance. No proof source or graph metadata was edited by
the reviewer.

## Published binding of the previous thirteen-file review

The reviewer independently read each of the eleven implementation
files and two audit source files from published Git commit

```text
1625f33e36e9a699f0e3815f58ff006f342c6947
```

whose verified Git tree is

```text
66e1fe03793340e51933bbe44d4780230cdbc903
```

Every one of their thirteen SHA256 values exactly matches the table in
`final-source-repairs-review.md`. This supplies the published binding
for that earlier frozen-checkpoint review, including the then-pending
Sewing and WindowArea changes. The historical review documents are
preserved unchanged.

The present comparison uses that published commit as its baseline. A
complete diff of the owned `NativeContinuationEndpointActual*` and
`NativeContinuationEndpointRelative*` Lean sources identifies exactly
the two changed files below. The other nine implementation files and
both audits have no further source changes in this checkpoint.

## Exact source fingerprints

Both files are under `JainFirst/Pairwise/`. The source owners supplied
the frozen hashes and the reviewer independently reproduced them.

| Source | Published `1625f33` SHA256 | Reviewed repaired SHA256 |
| --- | --- | --- |
| `NativeContinuationEndpointActualChainApplication.lean` | `415a9a67c66d4a4d9f13834db7f44095a60e819ad37583c48fbdd8762a9cddf3` | `680094f3f4f61ca41884d25d2a4b987e5c8030f3972b662473065496506cfcab` |
| `NativeContinuationEndpointActualWindowArea.lean` | `0e35445c633be7a2224e1779ea5efede7e12358e64471548e478dc11597a04b7` | `5f32d2d9fc5ae735ad1b9e9e84111ec11cbc83856ec640ca7e0ee30ab1bf76ad` |

## ActualChainApplication

The file adds `import all JainFirst.Floer.StripClassCore` and explicitly
includes `stripLabels` in the two simplifications proving the
`window_upper` fields, one for the one-way cap record and one for the
same-end relative record.

The inspected definition is

```lean
stripLabels L₀ L₁ b = Bool.rec L₀ L₁ b
```

Thus the upper-side goal is exactly the original `U`-membership goal
when the label is `true`. The new simplification makes that existing
definition visible; it neither swaps the two labels nor changes the
upper support. The membership evidence still comes from
`actualSewnWindow_upper_mem` for the same window and retained cuts,
followed by the same `hUpper` equality.

Every data field of `caps.cappedWindow` is unchanged. The negative cap,
finite window, positive cap, smoothness fields, lower sides, complete
seam equations, labelled boundary, and endpoint readbacks are the same
ones already reviewed. Both constructor types and all theorem
statements are unchanged; only the two proof fields and definition
visibility are repaired.

## ActualWindowArea

All public and private theorem statements are unchanged. The bounded
diff consists only of the following proof repairs.

### Affine derivative and monotonicity

The derivative proof for

```text
x -> a + (b - a) * x
```

uses `HasDerivAt.const_mul` followed by `const_add` instead of separately
adding the derivative of a constant. Its target derivative remains
exactly `b - a`. The strict-monotonicity proof now explicitly simplifies
addition commutativity. It still uses the original `a < b` hypothesis
and the positive affine scale, with no change to orientation or domain.

An already-closed final `rfl` is removed after the density
change-of-variables rewrite. No equation or hypothesis is changed.

### Closed physical strip

The proof explicitly names `Floer.closedStrip`, whose inspected
definition is

```lean
{z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1}
```

This is the same full physical domain used by the original
`ContinuationStrip.smooth` field and the same set
`univ ×ˢ Icc 0 1`. Removing the redundant/deprecated set-membership
simplification does not change the equality. The area proof retains the
within-derivative density on the full closed strip; it does not assume
a smooth extension across the clamped transverse boundaries.

### Literal full-area density reduction

The final bare `rfl` in the native-product area comparison is replaced
by explicit simplification of the local density and band names,
`NativeContinuationBoundaryCollar.fullArea`, `fullAreaDensity`,
`physicalCollar`, `planeAreaDensity`, and
`SmoothBundleForm.eval₂_apply`.

The reviewer checked the definitions. `physicalCollar` is exactly the
existing native band at the original physical clock and original lower
boundary. `fullArea` is the iterated integral of its full original
product-form density over the same ordered finite cuts and transverse
unit interval. `planeAreaDensity` evaluates that form on the
longitudinal derivative followed by the transverse derivative.
`eval₂_apply` expresses precisely the same ordered two-vector
evaluation.

Consequently this is the same density identity previously intended by
definitional reduction. No sign, normalization, planar projection,
compact-factor contribution, clock, or cut is changed. The preceding
derived integrability and product-integral argument is unchanged.

## Preserved original-contract acceptance

The complete source still constructs the actual endpoint caps and the
same canonical smooth cap-window-cap chain with original full-path
readbacks and labelled boundary. It still proves the exact correction

```text
integration(canonical capped-window ambient chain)
  - original physical strip-plus-collar area at the same cuts
  = negativeSewnArea - positiveSewnArea,
```

and the selected-family convergence and arbitrary positive allowance.
The same datum, packet weight, complete chord paths, original comparison
members, selected base parameters, charts, caps, and exhausting cuts
remain fixed through these applications. Both directions, all finite
nonnegative necks, and both independent relative parameters remain
covered. No new bound, integrability, decay, regularity, confinement, or
class-identity premise is introduced.

The exact `conditionalOn` recommendations in
`final-source-repairs-review.md` therefore remain applicable after
executable acceptance, with no additional arrows. Whole-strip class
identification, invariant `PolygonClass.areaEvaluation`, Maslov/Fredholm
comparison, and the total continuation-energy theorem remain separate
obligations. No manuscript correction is required by these repairs.

This acceptance applies to the two repaired hashes above together with
the other eleven unchanged source hashes bound to `1625f33`. Any later
source repair requires another bounded comparison. Strict output
receipts, audit execution, and source/artifact binding remain with the
independent validation lane.
