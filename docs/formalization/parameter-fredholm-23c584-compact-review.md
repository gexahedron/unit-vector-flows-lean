# Independent compact contract review for issue #249

Reviewed source: `codex/23c584-parameter-fredholm` at commit
`7e9d0e1a00fc1c3cd21bc5ec1cda9f6618a9ba9d`.
Reviewer: the moving Fredholm subagent, independently of the compact bridge author.
This is a mathematical source review. Compilation and the recursive axiom audits
were still pending when this review was written.

## Assessment

The compact bridge and the fifteen reused compact modules preserve the original
compact round-trip contract. I found no replacement by a zero-Hamiltonian
ordinary-strip operator, no supplied state-Fredholm premise in the terminal
constructor, and no identification of independently selected reference charts.
The proposed theorem is mathematically acceptable with its displayed hypotheses,
subject to successful Lean compilation and axiom evidence.

## What was checked

- **Original datum and parameters.** The state belongs to
  `selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2`, with the original forward
  and reverse families and both selected members retained. Both complete endpoint
  paths are Hamiltonian chords of the original datum `A`, as required for the
  round trip. The compact theorem places no zero-Hamiltonian restriction on
  `A`, `B`, or the interpolating datum.
- **One reference and one section.** `CertifiedFixedSphereProductReadout` retains
  the actual transport, frame, compact tube, feature, and readout formulas.
  `exists_retainedCompactSectionConstruction_with_certifiedGeometry` chooses it
  once and feeds its inherited readout into the given-reference constructor.
  The conclusion records `P.reference = C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout`.
  `P.sectionMap` and `P.linearization` are literal definitions using this same
  reference and the same principal/zeroth coefficients.
- **Actual cap and both original spectra.** The common cutoff is
  `R = |p₀.1| + 2`. `compactRelative_frozen_cap_slices` proves that the true
  datum at the cap values `±(R+1)` has the original endpoint Hamiltonian and
  almost-complex structure. It does not create a cap-one family or change the
  homotopy coordinate. The two spectral certificates use `chordFlow A 0`,
  the original complete input/output chords, and the unchanged weight `δ`.
- **The nonzero potential is retained.** The frozen-end construction uses the
  genuine Hamiltonian chord flow and its tangent transport. Its variational-gauge
  argument proves cancellation of the actual coordinate potential. The
  nonlinear zeroth coefficient is not set to zero. The limit-readout lemma
  proves equality of the nonlinear germs near zero in the retained domain,
  which justifies equality of their fibre derivatives.
- **Actual trace planes and exact completed operator.** The certified frame
  supplies the terminal trace projections and their decay. The original
  Lagrangian embeddings supply the closed-strip trace condition.
  `exists_exactStateOperator` identifies the strip jet operator with
  `P.linearization` by almost-everywhere evaluation on every state in the
  original weighted completion. The signed-end parametrix is then applied to
  this operator, with both its principal and zeroth-order potential.
- **The geometric derivative is attached to the same section.**
  `Compact.lean` applies the existing geometric derivative theorem to
  `P.reference`, `P.principal`, and `P.zeroth`, passing the state Fredholmness
  proved for that exact `P`. It holds the original Hilbert perturbation fixed
  and adds the actual real neck direction. The displayed `+1` is the index
  formula for this one-dimensional extension; it makes no additional Maslov
  or geometric index identification.

## Explicit scope

The terminal compact theorem still takes the original Lagrangian embedding
proofs, admissible weights, both endpoint spectral realizations, and
`ContinuationStripFullEndJets u δ`. These are visible analytic inputs, rather
than newly asserted theorems about their existence. In particular this bridge
does not itself construct compact full end jets directly from an original
packet-wide spectral-rate record. That adapter, if required by a stronger
downstream entry point, must be supplied separately or cited from an existing
producer. It is not a mismatch with the stated compact theorem.

This review does not certify completed-zero smooth recovery, atlas coverage,
surjectivity, numerical Maslov indices, or the entire paper proof. No change to
the paper is suggested by the source reviewed here.

## Reviewed implementation closure

The review covered `Compact.lean` and the following unchanged peer modules,
all prefixed `JainFirst.Pairwise.NativeRelativeContinuationSection`:
`CompactCertifiedFredholm`, `CompactCertifiedEnds`,
`CompactFrozenEndAttachment`, `CompactNormalizedEnds`,
`CompactCompletedFredholm`, `CompactCertifiedReference`,
`CompactCapEndJets`, `CompactLimitReadout`, `CompactSignedFrame`,
`CompactReferenceRetain`, `CompactGeometryAttachment`,
`CompactConstruction`, `CompactCoefficientTail`, `FixedZero`, and
`CompactOperatorCoefficients`. The bridge's existing
`compact_geometric_hasFDerivAt`, `compact_geometricDerivative_isFredholm`,
and `compact_geometricDerivative_index` suppliers were checked as well.
