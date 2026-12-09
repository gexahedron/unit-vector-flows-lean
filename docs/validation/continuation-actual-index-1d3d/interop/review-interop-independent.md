# Independent source review of the finite-H cross-PR consumer

Reviewer: `ownership_and_target`. Author: `paper_gap_review`.

**Result: PASS for the stated source-level construction and original-data
preservation. This candidate has not been compiled.** The two axiom guards
have not run, and this review does not promote the original blueprint action.
The candidate and its three peer dependency snapshots remain documentation
artifacts outside the 43 implementation roots and one Audit in the current
contribution manifest.

## Exact scope

The candidate constructs the supplied-tube coefficient witnesses from the
peer's generic theorem, retains those witnesses, constructs the literal joint
section and state linearization from them, and transfers the previously
constructed physical relative-index formula to the exact state derivatives of
these joint sections. Its final theorem is pointwise at the supplied original
families, parameters, strips and nonnegative necks. It does not select a global
regular H parameter, construct an atlas, identify a separately chosen peer
chart, or recover an erased frame certificate.

The reviewed candidate is `FiniteHJointRelativeIndexInterop.lean`, SHA-256
`c7cee49f19378cb57e94de4dffd7804746190e3cfd4c799964e61357ede7d1d8`.
The adjacent manifest is pinned to peer PR #173 commit
`296c03668280f3a7fe01d8da02beb4c224be055e` and owned checkout
`4a15fa8348e92c93036a3d83c02d035822fe0e5f`. The generic coefficient file is
Git blob `4a09262d8a14d6d47b9794abe4b2d722e560724f`.

## Supplied-tube coefficient construction

For each final strip, the new helper passes the retained
`FiniteHJointPhysicalReadout S p₀.1` directly to
`moving_coefficients_of_retained_readout`. The feature type and feature-jet
carrier are the literal finite products used by the dual-readout constructor.
The source clock has the required cap `|p₀.1| + 2`; it is not identified with
the frozen section's separate `T + 1` feature. The readout equality holds over
the full radius of this exact S, and the coefficient domain is the canonical
`ambientSphereOpen` domain. The bounded background, its first-jet identity and
its open domain are the actual retained witnesses.

The peer theorem's argument order, parameter type, native principal and zeroth
readbacks, and reference neck agree with the helper's arguments. It constructs
G/F and their smoothness/readback proofs; none of those four coefficient
obligations is added as an assumption of the final original-packet theorem.
No peer default inverse centre or independently selected radius enters the
proof.

## Same coefficients, section and linearization

The helper retains G, F and their smoothness proofs as existential witnesses.
Both Σ and L are let-defined from these same witnesses, the same background,
domain, physical tube, original weight and reference parameter. Σ is exactly
`S.spatialRelativeSection` with cutoff `|p₀.1| + 3`; L is exactly
`S.spatialLinearization` with those G/F frozen at p₀. These equalities are part
of the statement by construction rather than being lost behind an abstract
section-existence record.

The maintained `moving_section_realizes` theorem supplies smoothness of this
literal Σ. The owned same-tube theorem supplies equality of its reference
slice with the physical frozen section throughout the original open state
region, equality of their actual Fréchet derivatives at zero, and equality
of L with the frozen derivative. That theorem proves the slice equality from
the same physical residual on the dense smooth core and then uses continuity
and openness; it does not infer derivative equality from a zero-set
homeomorphism.

The helper correctly composes the derivative equality with the inverse of
`L = fderiv Ψ₀ 0` to return `fderiv(slice Σ) 0 = L`. Both equalities survive in
the final paired conclusion. This satisfies the witness-retention requirement
identified by peer issue #170: downstream composition can use the same G/F
and exact Σ/L expressions while they are in scope.

The public peer theorem exposes G/F existentially with their exact native
readbacks. It does not expose a separate equality to its private internal
`Coefficients.jointPrincipal`/`jointZeroth` recipe. The candidate correctly
makes no such extra claim. The fixed-state index composition uses the public
readbacks and literal section/linearization expressions, which it retains.

## Original data and relative class

The paired theorem invokes
`exists_finiteH_originalPhysicalRelativeIndex_withJointReadouts_of_originalPacketWeight`
and takes both readout witnesses from those exact final S. It preserves the
original packet weight, both independent nonnegative necks including zero,
both supplied families per strip, all supplied Hilbert parameters, both
original strip maps and their complete common input/output chord paths. It
also returns the original full-end, side, physical tangent and residual
readbacks of each frozen section.

The original form identification is definitional. `Family` is parameterized
by `StripData (NativeCylindricalEdgeFirst.edgeForm RD)`, and `edgeForm` is
`nativeLiftedCollarForm.prod (sphereProductForm RD)`. The displayed hω is its
maintained product symplectic proof's nondegeneracy conclusion. There is no
change of form or extra compatibility premise hidden in the application of
the generic coefficient theorem.

The `BOrig` definition in the final candidate is byte-identical to the block
in the existing dual physical relative-index theorem. The final Fredholm
statements and index identities are obtained only by rewriting with the
returned literal derivative equalities. Thus both L and the actual state
Fréchet derivatives satisfy the same oriented difference
`index(false) - index(true) = Native.maslov BOrig`. No absolute open-strip
index normalization, endpoint replacement or zero-neck special case is
introduced.

The reviewed tuple projections select, respectively, the original frozen
section's smoothness, residual and zero-value statements. The zero value of
the reference joint slice follows from the returned full-region equality at
zero and the original frozen zero value.

## Source and type review findings

The initial candidate omitted an open of `JainFirst.Pairwise` in its first
namespace while using `NativeCylindricalTestWindow`. The author corrected it
to `_root_.JainFirst.Pairwise` before the frozen hash above. All strip-domain
uses in the candidate are explicitly `Floer.openStrip`.

The final candidate has explicit local finite-dimensional instances for the
continuous-linear-map factors and a `ProperSpace` instance for its literal
feature-jet carrier in both namespaces. These are constructed from the
existing finite products, finite dart type and standard continuous-linear-map
instances. They do not add hypotheses to either theorem or alter any state
norm. The supplied-tube section theorem's `ProperSpace Z` requirement is
therefore accounted for at the source level.

No remaining mathematical or public-input mismatch was found. This is not a
claim that Lean elaboration, typeclass search, proof scripts or axiom guard
output have succeeded; those remain pending actual compilation against a
compatible peer source checkout and the final audited integration.

## Provenance and validation boundary

This review recomputed the candidate and manifest SHA-256 hashes and checked
all recorded local dependency byte counts, SHA-256 hashes and Git blob SHA-1
identities. The three peer source snapshots are unchanged copies identified
by the manifest. The five existing boundary bindings describe only the direct
imports leaving that absent peer subgraph. They are not a complete compiler
closure, binary qualification or build receipt.

The original `BOrig` block was compared directly, and the contribution
manifest was read to confirm that the candidate is excluded. No Lean command,
heavy runtime verification, source mutation in the peer lane, Git operation,
or blueprint status promotion was performed during this review. The
companion JSON binds the final source, dependency manifest, relevant maintained
contracts and this report.
