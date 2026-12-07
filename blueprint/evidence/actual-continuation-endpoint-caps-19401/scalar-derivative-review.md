# Independent review of the final scalar derivative repair

## Disposition and scope

**Accepted as a mathematically equivalent proof repair.** This report reviews
only the final scalar derivative change in
`JainFirst/Pairwise/NativeContinuationEndpointActualWindowArea.lean` against
the previously reviewed, published source at
`de49ce83b8e98885d71a6f970c374d999309bbf1` (tree
`cb10167ab0ba6017516bd9a57313aade826cbcb2`). It supplements, and does not replace,
`final-notation-area-review.md` or the earlier mathematical reports.

The original mathematical dispositions remain unchanged: after the separate
strict compiler and evidence gates pass, recommend **Conditional** for
`cylindrical-continuation-energy--endpoint-caps` on its original selected-data
application through `cylindrical-continuation-energy--fixed-boundary-collar`,
and **Conditional** for `cylindrical-continuation-energy--endpoint-area-bound`
on the original selected-data application of `endpoint-caps`. Their original
statements, prerequisite arrows and selected witnesses remain unchanged.

No proof source or graph metadata was edited during this review. The two
audit-root enumeration optimizations are outside this bounded review and have
their own independent equivalence reports; this report does not imply a
review of those changes.

## Exact source fingerprints

The reviewer recomputed these SHA256 hashes from the published baseline and
the current source respectively:

| Source checkpoint | SHA256 of `NativeContinuationEndpointActualWindowArea.lean` |
| --- | --- |
| Published `de49ce83b8e98885d71a6f970c374d999309bbf1` | `661fc067d8e544562022e497520055673b3551fb29bc80e1a342435d666e50b4` |
| Reviewed current source | `f0a21da063df140ca4d0ff0d3872439926c7a716f1026fea50e05878c92b05c5` |

At review time the local `HEAD` was the published baseline. The diff for all
eleven endpoint implementation modules contained only the one proof-body
change described below. The two audit roots also differed and are excluded
as stated above. This acceptance is bound to the exact current source hash,
independently of any subsequent publication commit.

## Inspected proof change

Inside `integral_planeAreaDensity_affine_transition_within`, the unchanged
local target is:

```lean
have hd (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a + (b - a) * x) (b - a) r := by
```

The previous proof body was:

```lean
  simpa only [mul_one] using
    ((hasDerivAt_id r).const_mul (b - a)).const_add a
```

The entire replacement is:

```lean
  exact (hasDerivAt_const_mul (x := r) (b - a)).const_add a
```

The replacement invokes the existing scalar-field derivative theorem
directly. At the project's pinned Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
`Mathlib/Analysis/Calculus/Deriv/Mul.lean` states:

```lean
theorem hasDerivAt_const_mul (c : 𝕜) :
    HasDerivAt (fun y => c * y) c x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
```

The reviewer inspected both that declaration and the generic
`HasDerivAt.const_mul` immediately before it, together with the
`HasDerivAt.const_add` alias in
`Mathlib/Analysis/Calculus/Deriv/Add.lean`. The latter derives the derivative
of `c + f ·` from the derivative of `f`, preserving the derivative value.
The pinned declarations were inspected through the exact-revision primary
source and the existing read-only package checkout; neither package source
was edited.

Consequently, with `𝕜 = ℝ`, `c = b - a` and `x = r`, the new proof first
establishes the derivative of `x ↦ (b - a) * x` as `b - a`, then adds the
constant `a`. It proves exactly the unchanged local target. It selects the
scalar-field specialization already present in Mathlib and avoids the
generic normed-algebra instance elaboration of the earlier expression.
There is no new mathematical hypothesis or additional axiom.

## Preserved contracts and geometry

The private change-of-variables theorem's statement and all four public
theorem statements are byte-for-byte unchanged:

- `integral_planeAreaDensity_affine_transition_on_strip`;
- `integral_planeAreaDensity_affine_transition`;
- `integral_planeAreaDensity_actualSewnWindow`;
- `integral_nativeArea_actualSewnWindow`.

The affine function, derivative, orientation, interval endpoints, transition
function and subsequent change-of-variables proof are unchanged. In
particular, the repair leaves intact the equality between the same actual
sewn window's integral and the original finite physical-strip integral plus
the actual physical-collar integral. It adds no integrability, regularity,
class-comparison or smooth-label-lifting premise.

Every other endpoint implementation module remains unchanged against the
published baseline. Thus the original datum, positive packet weight, full
endpoint paths, selected base parameters, charts, caps, cuts, actual collar
readbacks, canonical three-piece chain and both ordinary and relative family
applications are preserved. All previously accepted quantifiers remain
intact, including every nonnegative neck and both independent base
parameters. The same canonical chain still has exactly the difference of
the two cap areas as its finite-window correction, with the same convergence
to zero and eventual arbitrary-positive-error estimate. No new uniform
decay threshold is asserted.

The original selected-data conditions recorded in `source-review.md` and
`area-contract-review.md` remain the reasons for the two Conditional
recommendations. This repair neither discharges nor removes those original
route inputs. Whole-strip class identity, cut invariance, invariant
`PolygonClass.areaEvaluation` identification and the full energy argument
remain separate from the claims reviewed here. No paper correction is
required by this repair.

## Remaining acceptance gates

This is independent mathematical source acceptance only. Strict compilation
of the exact final source, the required origin/axiom audit runs and binding
of accepted executable artifacts to the final published source remain
separate gates. The review does not certify their completion or authorize a
status promotion before they pass. Historical reviews retain their original
source bindings and pending-gate qualifications.
