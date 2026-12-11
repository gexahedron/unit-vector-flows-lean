# Literal prescribed-transport neck alignment

Status: **uncompiled research source**. This checkpoint adds two signed
source theorems and four private helpers. It changes no production owner,
selected witness, workflow, paper, or action status.

## Exact result

For an original `NegativeCompactFrames T` or `PositiveCompactFrames T`,
let U be the physical ambient frame constructed from the same
`T.flow` and literal `T.spliced.Tu`. For every original admissible neck R,
let G be the ambient frame of the literal `T.spliced.field R`.
The theorem chooses one positive B **before all R**. At each R it defines
two constant continuous linear maps by the original matrices and their
canonical Gram left inverses at the physical endpoint midpoint.

The maps are mutual inverses, both have norm at most B, and identify G
with the shifted U on the whole original exterior region:
negative s <= -R/2-1 with shift +R, and positive s >= R/2+1 with shift -R.
At every interior point in the strict exterior, equality holds on a full
neighborhood. Equality of the complete ordinary derivatives follows.

The matrices at the anchor represent the same physical fibre because
the existing preglue `beyond` clause identifies that physical point.
Cancelling the common invertible left rotation at the anchor propagates
the same constant coordinate change to all exterior points. This is an
identity of the actual fields, not an identification of independently
chosen tubes.

## Uniformity and the fixed base

The two bases used by `RotationField.readMap` are fixed:
`u.map (mid, mid)` and `w.map (mid, mid)`. The existing
`T.preglue_mid R hR` rewrites the preglue midpoint to the latter for every R.
No continuity of a base-dependent tangent-frame selection over the sphere
is asserted. The source uses compactness only for the full rotation family
at one fixed base. Injectivity follows from the actual-frame certificate;
the already defined smooth Gram left inverse then has a compact image.
This gives the two norm inequalities used for B.

## Scope still requiring attachment

This result does not identify G with the derivative of an independently
chosen nonlinear tube. A later caller must use the original retained
frame/readout identity to connect the actual `W := T.frames R hR` tube
and its full brane trace planes. The exact coefficient and completed
operator attachment is a separate owner. No Fredholmness, surjectivity,
inverse norm, phase normalization, final splice estimate, or equality of
choice witnesses is concluded here.

The original weight is retained in T; this source does not use a weighted
translation isometry. The full original preglue and frame certificates,
maps, chords, brane records and alignments are unchanged.

## Dependencies and validation

The prescribed physical-frame factory is the frozen source at
92c4064300046f46da1df2cd945a74254663937d. Its generic gauge dependency should
use the refined source at 2e6b3473c7f16f12368c1f4e19c71dc2a44c2f7f.
Both remain uncompiled in this package. The Hamiltonian gauge checkpoint
212835c2a77fc3f3db056ef47d621138b937e34b is related work, not a needed
import of this owner.

PROVENANCE.json pins all directly checked primary sources and the
Mathlib compactness/matrix APIs. The BlockF2ClosedCore import-all is
explicit because the reused strip-neighborhood lemma is private there.

Validation here is full source review and exact byte/hash readback only.
No native parser, Lean compiler, fresh audit, or hosted validation has
run for this owner. Generated declarations must be collected by the
future actual-origin audit; this document does not predict their count.
