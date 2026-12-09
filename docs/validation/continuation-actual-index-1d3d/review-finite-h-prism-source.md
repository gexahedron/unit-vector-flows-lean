# Independent source review: finite-H original collar prism

Reviewer: `/root/paper_gap_review` (implementation owned by parent `/root`).

Status: **PASS for mathematical source contract at the hashes below.** This is a source review only. It is not a Lean acceptance record, cache receipt, or original-action closure certificate.

## Exact source snapshot

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHPrism.lean` | `0ca2ec00caaeefa0b9e4def0193e02a790523c94c655521d87b4d50cd0015a58` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHPrismClass.lean` | `c1ffe12f4aa259d24ca9fdbe69327e8c70af61ccf5c182d8cbd3f1efc2120c31` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHPrismClosedDifference.lean` | `79e6a6ed28fe42a51a3a1cc5b62a6464892be5d0ebc1ae354e265ede57df15f2` |

## Mathematical checks

1. `finiteHTaperedCenter` uses the literal original physical map at the same compact source point and the negative absolute taper `-((1-t)*compactClock forward T s)`. It preserves the planar/sphere target and does not change the Hilbert parameters, continuation datum, or complete chords. `finiteHTaperedCenter_readback` identifies its physical closed-strip readback with the second component of the existing `finiteNeckInverseGraph`; the sign and clock agree with `FiniteNeckGauge.lean`.
2. The prism start is the tapered inverse center and the prism finish is the maintained original unflattened collared square. The same source prism is reused for the pair; no individual open class is asserted to be invariant under tapering.
3. The lower prism row lands in the original outgoing fixed lower brane by the exact finite-neck gauge lower equivalence; the upper row uses the zero taper. These are the original lower/upper labels, not replacement supports chosen for the proof.
4. Independent real necks `T₀,T₁` are allowed. Full end agreement follows from the actual common input/output paths and from the two compact clocks having the same values at their longitudinal endpoints. The comparison does not assume equality of interior clocks or necks. No positivity is needed for this topological statement, so the zero-neck case is included without a limiting argument.
5. The signed difference has the same order `u-v` on both sides. The pair-prism theorem cancels the two complete end correction homotopies. This uses full end paths, not just four corner marks, and retains the actual signed-square convention.
6. `finiteH_originalCollaredClosedDifference_eq_tapered` identifies the same elements of the original labelled boundary kernel by `Subtype.ext`; it does not merely identify an unlabelled homology group or a numerical Maslov evaluation. The proof uses the existing readback of `actualCollaredClosedDifference` and the newly proved pair difference equality.

## Limits and remaining work

These three files prove the geometric class comparison needed by the finite-H index bridge. They supply no Fredholm assertion, numerical index, analytic relative loop, or Maslov equality; those must come from the same actual physical derivatives and certified frames. In particular, they do not justify identifying derivatives in independently selected weighted native charts. No manuscript correction is indicated by this source comparison: the resulting statement is the relative index/class convention used in v2 §3.1.
