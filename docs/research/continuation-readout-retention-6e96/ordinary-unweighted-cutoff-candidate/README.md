# Original ordinary cutoff fields on the actual unweighted carriers

**UNCOMPILED RESEARCH SOURCE. Independent source review pending.**
This is a separate extension of frozen cutoff source c488e3d6. No historical
source, production file, controller, manifest or compiler budget was changed.
No compiler was run. The workspace was offline during authorship and
publication; the exact text is preserved through the GitHub connector.

## Actual completed maps, with original geometry retained

The two signed theorems
`exists_negative_originalOrdinary_unweighted_patch_cuts` and
`exists_positive_originalOrdinary_unweighted_patch_cuts`
obtain the actual pair of StripFibreMap values from the preceding same-Q
constructor once at each admissible neck. They retain those same values,
their literal finite-frame formulas, both boundary-plane directions, and
their pointwise ordinary partition contribution. They do not choose a new
C, Q, frame family, weight, tube, phase, operator or displacement field.

The geometric C and T are still indexed by the original δ. StripFibreMap
itself has no weight parameter: the weight belongs to its completed
`sourceMap` method. Hence the SAME fields can be used at
`sourceMap 0 4`. Their norm bound is derived from their already proved
pointwise full first-jet bounds, rather than inferred from a norm inequality
at another weight.

For the same B fixed before every sufficiently large R, the new result gives:

| Actual production map | Carrier and bound |
| --- | --- |
| A.sourceMap 0 4 | Shifted ordinary planes to preglue planes; norm ≤ B(2+Dcut) |
| D.sourceMap 0 4 | Preglue planes to shifted ordinary planes; norm ≤ B(2+Dcut) |
| A.targetMap 4, D.targetMap 4 | Actual equation target; each norm ≤ B |
| nativeFibrePatch 4 a A | Original ordinary unweighted source to actual preglue unweighted source; norm ≤ B(2+Dcut) |
| nativeFibreSourceCut 4 a D | Actual preglue unweighted source back to original ordinary unweighted source; norm ≤ B(2+Dcut) |
| nativeFibreMerge 4 a A, nativeFibreCut 4 a D | Actual translated equation targets; each norm ≤ B |

Here Dcut is the existing cutoffDerivativeBound, and a is +R for negative
breaking and −R for positive breaking. The positive shifted plane field is
written as `shiftedStripPlanes C.planes (-R)`; the proof explicitly normalizes
the original `s - R` spelling to `s + (-R)`.

## The norm and translation proof

The preceding c488 source gives, on the whole open strip,
value norm ≤ B and derivative norm ≤ B + (64 Dcut/R)B for each field.
The additional eventual condition R ≥ 64 implies 64 Dcut/R ≤ Dcut.
The production `StripFibreMap.norm_sourceMap_le` therefore gives
the same B(2+Dcut) bound at weight zero. Its symbol contains the literal
three jet slots and the derivatives of the varying finite frames.

Production `translateStripSource` and `untranslateStripSource` preserve
the entire unweighted raw-jet norm and the genuinely shifted edge planes.
Their norms are ≤ 1. The target translation
`nativeStripTranslateLp` is the measure-preserving translation isometry.
Composing these actual maps with the same cutoff fields gives the four
displayed bounds. No estimate of weighted translation is used.

Two additional public theorems expose the exact almost-everywhere full-jet
readbacks of these actual source maps:

- the forward patch at z is stripFibreJetField A(z) applied to the original
  raw jet at z + (a,0);
- the reverse source cut at z is stripFibreJetField D(z + (-a,0)) applied
  to the actual preglue raw jet at that same translated point.

These follow from the production fibre transport and measure-preserving
translation identities. No smooth representative is chosen for a completed
input. Production `nativeFibrePatch_comp_sourceCut` and
`nativeFibreMerge_comp_cut` already cancel the translations exactly;
the c488 pointwise partition remains attached to the same fields.

## Exact gauge interface and its limits

The actual ordinary local model used by the gluing engine is the unweighted
directional operator for the original coefficient symbol and the chosen
slope. Production `exists_stripDirectional_rightInverse` requires the
same original weighted operator to be onto, the actual directional
operator to be Fredholm, the unit longitudinal coefficient identity,
and |a| ≤ δ. Its proof uses the injective directional source map and
the dense range of the directional target map. The directional source
map is not asserted to be an equivalence.

This extension supplies the genuine translated maps needed to splice such
an existing unweighted component inverse. It does not introduce an
invertible directional gauge, a new component inverse hypothesis, or a
replacement index-zero component. It does not discharge directional
Fredholmness, the retained ordinary kernel-rank/phase attachment, or the
component inverse construction. Those original same-witness inputs must
come from their existing retained suppliers.

Once the full unweighted glued inverse for the exact smooth-weight symbol
has been proved, production
`exists_weightedRightInverse_of_smoothWeightSpliceSymbol` performs the
final return to the SAME original δ. It takes the actual unit longitudinal
symbol identity and that already established inverse. Its precise norm
factor is

    exp(2 * |δ|) * (1 + |δ|).

The source gauge is `stripWeightGauge δ 0 P 4`; the proof applies its
inverse only to the final glued source. The target uses
`stripWeightTargetGauge δ 4`. The production norm bounds are uniform
over all plane fields, hence over the actual neck-dependent preglue planes.
No small-weight change or weighted translation isometry is needed for this
exact final transfer.

The new file deliberately does not duplicate that existing inverse theorem
or presume that the missing global glued inverse has been constructed.
Coefficient/residual defects, the central summand, both partition identities,
finite kernel control and the sliced inverse remain the separate integration
work being coordinated by root.

## Source status and dependency repairs

The c488 source and its earlier same-Q/frame ancestors remain frozen and
uncompiled. Recent actual Recovery diagnostics identify captured aliases in
ambient variable commands and closed-strip membership normalization.
This new owner spells original model/type objects directly in its ambient
commands; that spelling is a source-level precaution, not a successful
compiler claim. Historical fixes must remain separately recorded and tested.

Logical owner:
`JainFirst/Pairwise/NativeContinuationPreglueOrdinaryUnweightedCutoffMaps.lean`

Source SHA256: `e5ae0efdbbfcfdead2c25ff8d8686436a41bb860196288536c7888f091095836`

UTF-8 bytes: 18427; lines: 318.

Four public theorem commands and one private theorem command are written in
the source. This is not a generated declaration inventory or actual audit.
