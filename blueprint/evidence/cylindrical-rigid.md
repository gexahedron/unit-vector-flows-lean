# The complete original cylindrical rigid quotient

> **Publication recovery notice.** The mathematical argument and review below are preserved from the pre-outage verification. Its machine-evidence paragraphs refer to the original certificate with SHA-256 `9bde2a5d176f5f6bdca40160efe799814bdb836d602a7dcced780be30a6d1349`, whose bytes and full compiled-artifact manifest were lost. The [current recovery certificate](cylindrical-rigid.json) is a new record: it binds preserved historical strict receipts and fresh source/configuration/pin checks, and claims no new proof compilation or recovery of the missing compiled outputs. Read the [recovery boundary](cylindrical-rigid-recovery.md) and [independent recovery review](cylindrical-rigid/recovery/referee.md). The [unmodified original report](cylindrical-rigid/recovery/historical-report.md) remains preserved byte-for-byte.

**Lane:** `e351f`, 6 December 2026. **Action:**
`cross-block-equation--rigid-finiteness`.

**Verification is complete for the exact eleven new sources.** Fresh strict
checks and the comprehensive actual-origin audit passed. The
[verification certificate](cylindrical-rigid.json) records the source, compiler,
import, configuration, log and output bindings and distinguishes inherited
reuse from fresh compilation.

This contribution formalizes the index-one compactness and finiteness deduction
for the **entire original full-index-one translation quotient**, then applies it to the
literal outgoing members and incoming members before the chosen edge is replaced
`retainedData hQ W p s b`. The same datum, boundary embeddings, full ordered
chord paths, physical-section selection and original positive weight are
retained. In particular, the incoming application includes both crossing
fibres and every off-diagonal strip between distinct chords.

The selected-data application is **Conditional**, with exactly two
unfinished incoming actions: the relative chain energy--index identity
and all-strip regularity for that same selection. It does not assert an
unconditional Jain theorem. The strict compilation and recursive axiom
checks are recorded in [the verification certificate](cylindrical-rigid.json). The independent
mathematical and original-consumer review is in
[the referee report](cylindrical-rigid-referee.md).

## The mathematical reduction

Fix distinct original full chords and a sequence of actual strips whose
full selected Fredholm index is one. The relative chain identity first
proves that all these strips have the same physical energy. The argument
therefore applies to the whole carrier without an energy cutoff or a
finite list of homotopy classes.

1. **Exclude concentration at index one.** The actual local first bubble
   and separated profile-footprint budget give a retained matched chain
   with `chain.energy + 2π ≤ source.energy`. The relative identity then
   gives `chainIndex ≤ sourceIndex − 2`. Regularity of every actual
   retained level makes each full index nonnegative. At source index one
   this is impossible. The proof works for every constant full index
   below two and for the original sequence after arbitrary longitudinal
   shifts and subsequences. It does not apply the pre-existing
   index-two-only `ProfileBubbleMass` interface at index one.

2. **Construct exactly one complete limiting profile.** The confined
   selected-profile extraction supplies actual concentration mass and
   locally convergent maps. The previous step empties every concentration
   set. Essentiality then makes every retained profile nonstationary, so
   regularity gives each a positive integral full index. The zero-cost
   physical footprint budget and the relative identity bound their sum
   by one. An empty profile family would force eventual stationarity,
   contradicting the distinct original full chords. There is therefore
   exactly one profile, and the geometric endpoint matching gives both
   original full chord equalities. Its full index is one and its physical
   energy equals the source energy.

3. **Control both entire exterior necks.** The noncompact cylindrical
   target is not treated as compact. Its actual compact confinement set
   makes the relevant part of the lower boundary compact. The closed
   upper boundary and discrete intersections turn small original
   radius-two window masses into uniform control on both complete
   compactified exterior half-strips. The anchor at each end is the
   original chord; zero Hamiltonian makes that entire chord constant.

4. **Recover convergence in the original quotient.** Moving body cuts,
   both exterior-neck estimates, and the limiting strip's own two tails
   cover the full compactified source. This yields convergence of the
   actual shifted compactified maps. A bad-subsequence argument retains
   the same selected profile and centres and proves convergence for the
   whole extracted sequence. The induced native strip topology and the
   original quotient map then give convergence of the unshifted
   translation classes. Retargeting endpoint proofs preserves the
   physical map; its original energy and the same relative identity
   identify its full native index.

5. **Isolate the actual regular limit and prove finiteness.** The selected
   physical translation vector is a nonzero vector in the kernel of the
   very same weighted derivative. Surjectivity and full index one give
   an onto phase-restricted derivative of index zero. The actual weighted
   represented phase-zero carrier is homeomorphic to an open neighbourhood in
   the original native quotient, so that quotient point is isolated.
   The convergent quotient subsequence is eventually equal to it. An
   injective sequence in a hypothetical infinite index-one carrier would
   contradict this eventual equality.

No no-bubble statement, single-profile compactness statement, quotient
convergence statement, isolation statement, finite subcarrier, or
finite-realized-classes conclusion is assumed in the finiteness theorem.
Each is constructed by the preceding steps.

## Exact original-member applications

`retainedData_outgoing_indexOneQuotient_finite` and
`retainedData_incoming_indexOneQuotient_finite` in
`JainFirst/Pairwise/NativeCylindricalRigidAligned.lean` apply the deduction
to the retained aligned members added on main by the parallel cylindrical
family lane. They derive:

- zero Hamiltonian from the same `retainedData`;
- compact confinement from the actual buffered common rectangle and all
  compact sphere factors;
- the original closed Lagrangian lower and upper graph embeddings;
- the first-bubble cost from the original moved-lower and remaining-factor
  even-period theorems and the trace geometry;
- finiteness of the complete original chord carriers;
- actual tangent complementarity of those same boundary embeddings.

The exact remaining hypotheses are `RelativeChainEnergyIndex` and
`AllStripsRegular δ` for the supplied same selection, together with the
original selector margin `η ≤ r`. That margin is not a new weight choice:
`CylindricalAlignedMembers.joint_selection_cap` exports
`δ < η ∧ η ≤ r` for the already retained weight. A bare dependent-function
selection does not itself imply this numerical relation, so the
application keeps the original witness explicit. Neither `δ` nor the
section family is shrunk or replaced.

The incoming theorem requires exactly `edge ∉ s`, so it includes the base
stage `s = ∅` and every later stage before that chosen edge is replaced.
The outgoing theorem applies at every original stage. Both
use the actual buffered window `WB := bufferedWindow W`, preserving the
common-rectangle convention already corrected by the aligned-member
contribution.

## Relation to the manuscript

The reviewed manuscript defines rigid strips as nonstationary strips of
full Fredholm index one modulo real translation. Its fixed-index energy
discussion combines fixed ends and index, compactness, regularity and
index restrictions to obtain finite rigid counts. The new
`indexOneQuotient` is exactly the corresponding full subset of the native
translation quotient; it includes every actual index-one representative
and imposes no class or energy restriction.

The proof does not silently replace this carrier by all topologically
isolated points without proving a converse index theorem. For the
manuscript's index-one carrier, only the proved index-one-to-isolation
direction is needed. The independent reviews found no manuscript change
required for this argument. This is a review of the present contribution,
not a claim that the entire manuscript has been checked.

There is a separate downstream interface to preserve. Some existing
cylindrical diagonal-count transports use `Floer.SplitProduct.IsolatedStrip`, the
carrier of topologically isolated orbits. To reuse those transports for
the full index-one matrix, the reverse isolated-to-index-one implication
still needs its own cylindrical proof. The current weighted quotient
chart parametrizes represented zeros; it cannot by itself prove that
every nearby completed zero is represented by a smooth finite-energy
native strip. The proper-stage analogue first proves exactly that
recovery statement. This contribution does not claim that broader
isolated carrier finite or promote the downstream geometric count
assembly. `V2.CountProblem.Rigid`, defined by index zero of its supplied
family problem, is a different interface and should not be confused with
`Geometry.Rigid` or `IsolatedStrip`.

## Scope and parallel work

The contribution adds eleven `NativeCylindricalRigid*` modules, including
two audit modules. One separately announced dependency
cleanup replaces the broad `SelectedBubbles` public import in the existing
`CrossBlock/Mass/BubbleCostSphere.lean` with the precise public orientation
and degree owner, `JainFirst.Native.BlockC2SphereDegree`. Its declarations,
proof bodies and other imports are unchanged. The initial deletion-only
attempt failed strict checking because the orientation was then private;
that attempt supplies no accepted evidence. The replacement has an additional acceptance gate: fresh
strict checks of the changed module, its existing mass and P9 audits,
and `NodeSummaryAudit`, covering the affected reverse-import consumers
together with the new rigid audit. The original cross-block energy/index
sources, regularity selectors, Quadradot's
quotient work, aligned-member sources, continuation, disc smoothing,
ordinary conservation and coherent-collar work are preserved. The
blueprint update changes only this action's evidence and Conditional
status, retains its mathematical statement and prerequisite arrows, and
reuses the frozen graph positions. The two existing current source-library
entries for `BubbleCostSphere.lean` are bound to its certified replacement
hash; each retains the previous hash and a separate link to the current
verification, with its original action scope and historical evidence
preserved. No manuscript file is changed.
