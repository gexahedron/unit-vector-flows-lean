# Retire the duplicate homotopy compactness assembly

Baseline: `b8a70fa9593ce6608692b0c32701b776537c02a9`.
Candidate: `continuation-homotopies--parameter-compactification`.
The original action is an assembly of full compactness for the required
low-dimensional family. Its evidence expressly leaves the manifold charts
downstream. This review does not identify that action with the stronger
general `NativeInterface.V2.CompactificationAcceptance` record.

The candidate saves one Open action, with no new action and no strengthening
of a retained statement. In every consumer, replace the retired dependency
by all of its original prerequisites. The exact eleven consumer rewrites and
the entire original record are in `continuation-compactification-candidate.json`.
The other four continuation retirements in this directory are counted
separately. No graph, Lean source or manuscript is changed by this report.

## The same carrier and topology

Fix the original graph, proper stage, selected cylindrical datum A, complete
outer chords x and y, common positive weight, the two selected K members,
and the single selected relative perturbation c*. Write H_tau for precisely
H_(tau,c*). No family member, chord, frame, weight, class or parameter is
selected again.

Let U be the entire index-zero native parametric fibre with tau >= 0. Thus
the zero-neck solutions are still in U at this stage. Let F be the disjoint
union of the actual composition configurations and the actual interior
end-breaking configurations, with only the autonomous component quotiented
by translation. This is exactly the carrier in the unchanged action
`parameter-convergence-topology` and in `index-zero-boundary-classification`.

Retain the topology constructed by `parameter-convergence-topology` on
U disjoint-union F. Its original conclusion is metrizability, extension of
the native topology, and exact agreement of convergence with the prescribed
parameter, canonical-window, energy and original-class limits. Its original
assumptions expressly require uniqueness of the represented H-limit and
agreement with the native interior topology. **Those requirements remain
Open in that same action.** The proposed retirement does not infer either
of them from a list of possible limits.

## Why the added carrier is finite

For fixed outer chords, a composition configuration is an actual index-zero
K1 strip and an actual index-zero K2 strip, with a matching complete middle
chord of the retained intermediate datum A'. The unchanged action
`continuation-maps--finite-counts` supplies the whole original K fibres,
without an energy cutoff. The retained selected cylindrical packet supplies
the finite complete chord carrier; the actual end-block construction retains
that packet. A finite union over those middle chords of products of the two
finite K fibres is finite.

Concretely, `CylindricalAlignedMembers.retainedData_outgoing_chords_finite`
and `retainedData_incoming_chords_finite` in
`JainFirst/Unconditional/CylindricalAlignedMembers/Chords.lean` apply to every
original `retainedData hQ W p s b`. The incoming theorem asks exactly for
the retained proper-stage condition `edge ∉ s`, including the empty stage.
Their complete chord paths are unchanged by this application.

An interior end-breaking configuration contains one original index-minus-one
H pair (tau,w), with tau strictly positive and finite, and one nonstationary
autonomous index-one strip of A modulo precisely its translation. The
unchanged action `homotopy-count-finiteness` makes the whole H fibre finite,
including its parameter value. The accepted `end-blocks` construction and
its selected-cylinder rigid-finiteness inputs give finiteness of the original
autonomous index-one quotients for every ordered complete chord pair,
including equal endpoints. Again the complete middle-chord carrier is finite,
and there are only the two attaching ends. Consequently this carrier is
finite as well.

The precise autonomous theorem is
`CylindricalEndBlocks.selectedStageRigidFinite_all` in
`JainFirst/Unconditional/CylindricalEndBlocks/FullIndex.lean`, applied to
the already selected tuple and its original `SelectedStageRigidFinite`
certificate. It does not choose a fresh cylindrical member. The local
source hashes of both finite-chord and autonomous-finiteness files match
their historical accepted inventories.

These are already explicit inputs of `parameter-convergence-topology`:
`homotopy-count-finiteness`, `continuation-maps--finite-counts`, and `end-blocks`.
The original end-breaking-collar and composition-collar assumptions also
record this same finiteness and the same carriers. No finiteness of all
unbroken index-zero H solutions is asserted or used.

## Compactness from the retained extraction

For an arbitrary sequence in U, `parameter-fixed-index-energy` provides
one bound for its original H_tau energies, since the state index is zero
and the complete outer chords are fixed. Pass to a subsequence on which
tau converges in the compact extended nonnegative interval [0,infinity].
This is the ordinary compactness of the parameter interval; it does not
compactify the solution maps or replace their parameter values.

Apply the unchanged `parameter-ordered-levels` to that same subsequence.
Retain its levels, physical centres, maps and all subsequent restrictions.
The unchanged matching, class and index actions and
`index-zero-boundary-classification` put the limit in exactly U or F and
exclude all bubbles and unlisted extra levels. The original
`parameter-limit-energy` supplies total energy convergence, including the
escaping-neck case. The original `parameter-limit-classes` preserves the
actual class attachment. For an unbroken limit,
`parameter-unbroken-convergence` supplies convergence of the unshifted maps
on the full compactified square. The exact convergence equivalence in the
retained topology therefore makes this a genuinely convergent subsequence
in U disjoint-union F. Common planar confinement remains supplied by
`parameter-confinement` and the original common-window inputs.

Now take any sequence in U disjoint-union F. If it visits F infinitely
often, finiteness of F gives a constant subsequence. Otherwise it is
eventually in U, and the preceding paragraph gives a convergent subsequence.
Thus the whole retained topological space is sequentially compact.

The pinned mathlib theorem `compactSpace_iff_seqCompactSpace` proves that a
pseudometrizable space is compact exactly when it is sequentially compact.
Its source is `Mathlib/Topology/Sequences.lean` at the project's unchanged
mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is applied
to the topology already supplied by `parameter-convergence-topology`.
There is no second topology to compare.

The finite-remainder split uses only the existing `Set.Finite.isCompact`,
`IsCompact.tendsto_subseq'` and native extraction, or directly the elementary
constant-subsequence argument. The same split is already written in
`FaceCollars.seqCompactSpace` in the project. Its collar-specific topology
is **not** instantiated here: only the general mathematical argument and
the pinned mathlib compactness theorem are needed.

The separate index-minus-one H fibres already have their full compactness
and isolation accounted for in the unchanged
`index-minus-one-single-level`, `parameter-unbroken-convergence` and
`homotopy-count-finiteness` actions. They introduce no additional carrier
or topology at this assembly step.

## What remains downstream

This argument establishes compactness of the retained metrizable carrier.
It does not establish that every listed broken point is approached by a
native solution. The unchanged composition and end-breaking collar
producers provide those approaching arcs in exactly this topology; the
identity collar provides the half-interval at tau=0. Their existing
coverage and embedding statements, and
`parameter-boundary-topology`, retain the full manifold, exact-boundary
and density conclusions needed by the weighted boundary identity.
No consumer is redirected to an assertion that topology plus extraction
alone proves density. The final statement and all actual collar obligations
are preserved.

The larger proposed collar-first reordering is not credited. The accepted
generic `FaceCollars.exists_compactification` also requires uniqueness of
the prescribed convergence relation and an exact equivalence with every
collar tail. The present H-family uniqueness requirement is still in
`parameter-convergence-topology`; the existing fixed-K native uniqueness
theorem does not itself supply the varying-H energy-density bridge.
Moreover the existing H collar, coverage and closeness contracts explicitly
refer to the retained topology. They remain unchanged and retain their
current order.

## Source and count checks

The local read-only mathlib source has the exact pinned revision and exact
Git blob contents. SHA-256 values and the supporting project-source hash
are recorded in the accompanying JSON. This audit invokes no compiler and
makes no new source-acceptance claim. The reused topology theorem belongs
to the project's already pinned dependency.

On the 155-Open baseline this candidate alone gives 154 Open. Together with
the four separately reviewed continuation retirements it gives 150 Open,
with no new actions. The accompanying machine-readable check verifies that
the complete original prerequisites survive at all eleven consumers and
that both the individual and combined graphs have no missing dependencies
or cycles. Other agents' proposed retirements and the two reserved disc
retirements are not included in this accounting.
