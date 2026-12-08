# Independent final notation and area-reduction review

Date: 7 December 2026. Reviewer: the independent `contract_review` agent.

## Verdict and validation boundary

**Mathematical source verdict: accepted.** The four frozen repairs below
preserve the accepted original endpoint-cap construction and exact
numerical endpoint-area correction construction. No material theorem
statement, hypothesis, selected witness, physical map, endpoint path,
boundary support, parameter range, or quantifier order changes. No
conclusion is weakened and no geometric premise is added.

The original post-validation recommendations remain **Conditional**:
endpoint-caps on its original fixed-boundary-collar input, and
endpoint-area-bound on its original endpoint-caps input. Their original
statements and prerequisite arrows remain unchanged.

Strict retries are queued at this source-review checkpoint. This report
does not certify their results, either contribution audit execution, or
artifact binding. Those remain separate acceptance gates. The reviewer
edited only this evidence document; historical reviews, proof source,
and graph metadata are unchanged.

## Exact comparison and fingerprints

The published baseline is
`1625f33e36e9a699f0e3815f58ff006f342c6947`, tree
`66e1fe03793340e51933bbe44d4780230cdbc903`. Its thirteen owned source
hashes were already independently bound to
`final-source-repairs-review.md` in `last-compiler-repairs-review.md`.

The reviewer compared the complete current diff of the owned
`NativeContinuationEndpointActual*` and
`NativeContinuationEndpointRelative*` Lean sources against that
baseline. Exactly four files differ. All paths below are under
`JainFirst/Pairwise/`.

| Source | Published baseline SHA256 | Reviewed frozen SHA256 |
| --- | --- | --- |
| `NativeContinuationEndpointActualChainApplication.lean` | `415a9a67c66d4a4d9f13834db7f44095a60e819ad37583c48fbdd8762a9cddf3` | `680094f3f4f61ca41884d25d2a4b987e5c8030f3972b662473065496506cfcab` |
| `NativeContinuationEndpointActualWindowArea.lean` | `0e35445c633be7a2224e1779ea5efede7e12358e64471548e478dc11597a04b7` | `661fc067d8e544562022e497520055673b3551fb29bc80e1a342435d666e50b4` |
| `NativeContinuationEndpointRelativeApplication.lean` | `0c324e212ad2188d3f0716f4cbc895d155e7fe256f11cdf6cb813a1b3a19200c` | `eabda85ed448a292226a1f51fd6a476a9e4bf6fdd20f37af5cb1e3c84cbb0c48` |
| `NativeContinuationEndpointActualAreaApplication.lean` | `c62409dc8dba258f7d809f53f3b5cd95b15210ee3db73e96bdd7e2e792b8826d` | `aebc2effa4a04e5002bf542019955ca16f371763d7f423e0d434bcd547f2603e` |

The other seven implementation modules and both audit sources are
unchanged from that published baseline. These four repaired hashes
together with those nine unchanged hashes identify the reviewed
thirteen-file source checkpoint.

That complete reviewed checkpoint was subsequently published as
`de49ce83b8e98885d71a6f970c374d999309bbf1`, tree
`cb10167ab0ba6017516bd9a57313aade826cbcb2`. The reviewer independently
hashed all thirteen sources from that Git commit and from the current
checkout; every hash matches the reviewed values. This binds the
mathematical review to the exact published source without claiming
compiler or artifact acceptance.

## ActualChainApplication

This file is unchanged from the version reviewed in
`last-compiler-repairs-review.md`. It exposes `StripClassCore` definitions
and explicitly simplifies `stripLabels` in the two proofs of the
canonical window's upper-side membership.

The original definition is `stripLabels L0 L1 b = Bool.rec L0 L1 b`.
At the upper label this is exactly the same `U`-membership supplied by
`actualSewnWindow_upper_mem` and the retained `hUpper`. No label is
swapped, no support changes, and all maps, cut sequences, smoothness
fields, complete seam equations and chain orientations are unchanged.

## ActualWindowArea

All public and private theorem statements remain unchanged. The earlier
accepted repairs remain: an equivalent scalar derivative constructor,
explicit addition commutativity for strict monotonicity, removal of an
already-closed final proof step, and explicit identification of the
original `Floer.closedStrip`.

### Definition visibility and closed-strip membership

The additional `import all Mathlib.Basic.Real.Basic` exposes existing
real definitions to elaboration. It introduces no new mathematical
assumption and does not change any density, function or theorem
statement.

The closed-strip set equality now also simplifies `mem_ofPred_eq`.
This exposes membership in the same predicate-defined set

```lean
Floer.closedStrip = {z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1}
```

and preserves its equality with `univ ×ˢ Icc 0 1`. The proof still uses
the original `ContinuationStrip.smooth` and the same within-derivative
strip area density. There is no stronger extension or differentiability
hypothesis.

### Whole-function equality under differentiation

The native full-area comparison now explicitly proves the local fact

```lean
NativeContinuationBoundaryCollar.physicalCollar
    W.outgoingProfile W.incomingProfile clock u =
  NativeContinuationBoundaryCollar.collar
    W.outgoingProfile W.incomingProfile
    (fun s => clock (stripParameter s))
    (fun s => stripMap u.map (s, 0))
```

by `funext` and definitional reduction. The reviewer checked the
original `physicalCollar` definition: this is equality of the complete
functions on the physical plane, not merely equality of values on the
finite integration rectangle.

It is therefore legitimate to use this equality inside `mfderiv` when
reducing the density. The named fact is proved locally from the
definitions; it is not an additional supplied hypothesis. The final
simplification expands the same `fullArea`, `fullAreaDensity` and
`planeAreaDensity`, using `SmoothBundleForm.eval₂_apply` for the same
ordered longitudinal and transverse derivative vectors.

The physical clock, original lower boundary, complete compact factors,
native product form, positive affine orientation, cuts, and iterated
integration domain are unchanged. The exact window equality still
adds the original physical strip area and the actual collar area, with
no sign or normalization change and no new integrability premise.

## Final cap and area application notations

In both `RelativeApplication` and `ActualAreaApplication`, only two
local notation definitions change from dot-projection syntax to the
explicit corresponding functions:

```lean
NativeCylindricalTestWindow.outgoingProfile (WB)
NativeInterface.V2.BraneData.support (upperBrane edge hR s)
```

The reviewer inspected the upstream definitions. `outgoingProfile`
is exactly the original outgoing test profile of the same window, and
`BraneData.support` is the range of that same brane's embedding.
`upperBrane edge hR s` remains the original completed trace times the
retained untouched stage. `WB` still expands to the same
`bufferedWindow W`, and the lower factor is unchanged.

Thus `FixedLower` and `FixedUpper` denote exactly their prior sets.
The expanded application statements and all proof bodies retain their
mathematical content. No family, datum, chord, support, or parameter
is replaced by these notation repairs.

## Original-contract conclusions preserved

The contribution continues to construct and identify the same actual
full-product caps, actual collared-square paths, common smooth finite
window and signed smooth ambient chain. It continues to prove

```text
integration(canonical capped-window ambient chain)
  - actualStripAndCollarArea at the same two cuts
  = negativeSewnArea - positiveSewnArea,
```

with convergence to zero and any prescribed positive allowance for the
same selected one-way and literal relative producers.

The original packet and weight, full input/output chords, comparison
families, selected base parameters, charts, caps, and exhausting cuts
are retained. The charts still precede the allowance, neck, both
independent relative parameters, and strip; every finite nonnegative
neck and both directions remain covered. The eventual cut index may
depend on the strip and neck, exactly as previously reviewed.

Accordingly the exact Conditional recommendations and original arrows
in `final-source-repairs-review.md` remain valid after the executable
gates pass. No extra regularity, area, decay, confinement or class
hypothesis is needed for these constructions. Whole-strip class
identification, invariant class-area evaluation, Maslov/Fredholm
comparison and the complete continuation-energy theorem remain
separate original actions. No manuscript correction is required by
these repairs.

The reviewer reproduced the four frozen hashes above. Any subsequent
source change requires a further bounded comparison before the final
source/evidence acceptance record is closed.
