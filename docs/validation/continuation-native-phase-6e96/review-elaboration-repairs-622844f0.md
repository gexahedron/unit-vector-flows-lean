# Independent review of explicit family premises and alias updates

**PASS for the source mathematics and fidelity to the intended conditional
attachment argument.** Reviewed local commit:
`622844f0e7079d49c220d75407a8fc6c795d4afb`, compared with
`ffe34ddd0358824faa5e1cddf8ce57f3bc08761e`.

The published source is `2167fb1d0a71b9caa2e730c5b55f38ad44959467`.
Its GitHub Git-data commit records the exact same tree
`5354e78d718789e2d804153ed3b9ac472233a1e4` reported for the reviewed local
commit. The publisher checked that tree binding before its docs-only update.
The two implementation hashes below were independently checked locally before
the host disconnected.

| File | Reviewed SHA-256 |
| --- | --- |
| PhaseAttachment.lean | `fd9e2276a6ffca4b515cb37c2f6b04e03403fa37f32b077f47c4c3b4d9904640` |
| PhaseColumnOperator.lean | `cf8a6b15dac53d0c2c7ca9e4219e1dc96cd3d5b357da1885e3c8f5f1b2f6ea53` |

## The family bounds require their geometric premises

The source had already declared the family hypotheses `hball` and `hpullback`
in its `FamilyBound` section, and both proofs used them. Section variables
that are absent from the written conclusion were not automatically included in
the theorem parameter lists. The added `include hball hpullback` makes these
intended assumptions explicit in both family theorems.

This is a parameter-list correction to previously noncompiling source. The
resulting elaborated statements must not be described as byte-identical to
former statements or as unconditional bounds on arbitrary supplied functionals.

The actual premises remain geometric and definitional:

- For every family member, every point in the fixed phase-test support, and
  every displacement in that tube's full original ball, `hball` gives membership
  in the original reference chart and equality of the actual reference-chart
  map with the transported tube.
- For every family member and every source state in its original coordinate
  region, `hpullback` identifies the actual physical phase integral with the
  supplied continuous linear functional `L q` on that state.

Neither premise assumes a phase-norm bound, exponential decay estimate, small
operator defect, or inverse. The proof first applies the independently proved
uniform estimate for the literal source reader. It then uses the full-ball
attachment theorem to identify the supplied `L q` with that reader. The same
positive constant is selected before the family index, and the same original
weighted source and operator norm are retained. This is precisely the
conditional attachment argument described in the existing source and scope
reviews. Realizing the geometric hypotheses on a retained native family remains
separate work, so no manuscript change is indicated by this formal parameter
correction.

The additional explicit intermediate fact
`hi : w.2 ∈ Ioo (0 : ℝ) 1 := K.interior hw` merely reveals the same strip
membership before simplifying translation in the first coordinate. It changes
no hypothesis or bound. The local `linter.unusedSectionVars` setting suppresses
only that linter; it does not alter the kernel, propositions, or existing
manifold instance.

## Exact alias replacements

`PhaseColumnOperator` replaces `ContinuousLinearMap.sub_apply` by `sub_apply`
and `ContinuousLinearMap.smul_apply` by `smul_apply` in one simplifier list. The
pinned mathlib file `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean`
declares the former names as deprecated protected aliases of
`_root_.sub_apply` and `_root_.smul_apply`. Thus the replacement uses the same
pointwise subtraction and scalar-action equalities. All five theorem statements
and the actual `physicalPatchedColumnMap` definition are unchanged.

## Required final evidence

The final fresh audit must print both geometric family premises in the complete
types of `exists_uniform_neckScaled_physicalFunctional_bound` and
`exists_uniform_physicalFunctional_decay_bound`. This condition is explicit in
`final-evidence-checklist.md`; merely counting the same public theorem names
would not check it. The read-only verifier pins the new reviewed source hashes
but does not replace this independent interpretation of the printed types.

No compiler was invoked by this reviewer. This report was completed from the
preserved source-review transcript after the local host disconnected; it is a
source review, not a reconstructed producer receipt. Fresh executable acceptance
is still pending, and the full native sliced-inverse action remains Open.
