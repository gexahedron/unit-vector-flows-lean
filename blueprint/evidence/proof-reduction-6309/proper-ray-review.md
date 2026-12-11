# Independent review of the existing exact proper-ray proof

**Subsequent evidence:** the compiler-pending stage recorded below was resolved
by the fresh exact-source run and independent final acceptance in
`proper-ray-acceptance.md`. The complete archived receipts are verified by
`proper-ray-verification.json` and `verify_proper_ray.py`. This document retains
the original source-review scope and reasoning.

## Decision and scope

**Source-level mathematical review: PASS. Compiler and artifact acceptance:
pending.** This report supports Quadradot's existing claim
[`#270`](https://github.com/gexahedron/unit-vector-flows-lean/issues/270).
It does not claim that action, edit its sources, promote its blueprint status,
or count its proof as a new simplification by this reviewing session.

The reviewed repository snapshot is
[`87902d293203e075fdf8d377aa7db3c0acc51da7`](https://github.com/gexahedron/unit-vector-flows-lean/commit/87902d293203e075fdf8d377aa7db3c0acc51da7).
The seven implementation/audit files and the four local helper sources are
bound separately in `proper-ray-source-bindings.json`. The reviewed source
already contains a theorem for the **entire original action**; no external
classification theorem or new geometric hypothesis is needed.

The decisive declaration is
[`JainFirst.Topology.ProperRay.exists_exactProperRay`](https://github.com/gexahedron/unit-vector-flows-lean/blob/87902d293203e075fdf8d377aa7db3c0acc51da7/JainFirst/Topology/ProperRay.lean).
Its parameters are an arbitrary topological space `Y` with `T2Space Y`, the
original local-real condition, the original continuous map from the closed
nonnegative real half-line, and escape from every actual compact subset of Y.
Its conclusion is `Nonempty (ExactProperRay c)` for that same `c` and topology.
There is no second-countability, connectedness, compactification, pre-existing
ray, or old-parameter injectivity premise.

## Full contract comparison

| Original obligation | Existing implementation |
| --- | --- |
| Continuous, injective ray in the original target | `gamma_continuous`, `gamma_injective` |
| Properness in that target | `gamma_proper : IsProperMap gamma` |
| Open embedding on the positive ray | `gamma_positive_open` |
| Original times with a unit gap | `times_step` |
| Equality of every strict tail, in both directions | `strict_tails` |
| Pointwise original-time representation of the same ray | `reader_value` |
| Exact old times at integer new parameters | `reader_integer` |
| Old time in `[t_n, t_n + 1]` within each new open unit interval | `reader_slab` |
| Bounded original time on every bounded new prefix | `reader_prefix_bounded` |
| Original time tends to infinity | `reader_tends_to_infinity` |
| Divergence equivalence for arbitrary sequences of new parameters | `reader_sequence_iff` |

The slab upper endpoint is literally **`t_n + 1`**, not `t_(n+1)`.
`oldWindow s` is defined by the real interval `[s.val, s.val + 1]`.
This stronger statement is present in the original action and is proved by
the implementation. The proof does not silently weaken it to a longer window.

The local-real predicate says that every target point has an open neighbourhood
with an open embedding into the real line. Its adapter to an open partial
homeomorphism uses exactly that neighbourhood. Neither its target topology nor
the topology on the source half-line is replaced.

## Mathematical proof audit

### Last visits and the actual additive windows

`ProperRayLastHits.lean` first proves existence of a greatest old time at which
the curve has any prescribed attained value. Escape bounds the inverse image
of its singleton; Hausdorffness makes that fibre closed; its inclusion in a
bounded closed interval makes it compact. The greatest-point theorem for its
real coordinate therefore supplies a last visit.

The recurrence starts at the last visit to `c(0)`. Given `t_n`, the next
time is the last visit to **`c(t_n + 1)`**. Consequently

* `t_(n+1) >= t_n + 1`;
* `c(t_(n+1)) = c(t_n + 1)`;
* `c(t_n) != c(t_(n+1))`;
* each `t_n` is the last visit to its own value;
* `t_n >= n`.

The second property lets the compact-path theorem choose the next arc inside
the image of the **original additive unit window**, even when the next last
visit occurs much later. This is the reason the strong reader-slab bound holds.

### Separation in the original locally real topology

`ProperRayArcBarrier.lean` proves that the image of the open interior of an
injective compact arc is open in Y. It invokes the existing
`NativeCurveLocalFullness.image_mem_nhds_of_realCoordinate`, whose hypotheses
are continuity, local injectivity and one real coordinate at the image point.
That donor uses the intermediate value theorem and monotonicity of a continuous
injective real function; it assumes no manifold classification or fullness
conclusion.

The full compact arc image is closed by Hausdorffness. A preconnected subset
avoiding the two endpoint values is consequently contained either in that
open arc interior or in the open complement of the full arc. If it contains a
point outside the arc, it lies entirely outside it.

An old strict tail is preconnected because it is the continuous image of an
open real interval. Once both arc endpoints have had their last visits, that
tail avoids them. Escape from the compact arc supplies a point outside it.
Thus the entire later tail avoids the preceding arc. This argument takes place
before, and does not assume, any desired compactification.

### The selected arcs and their intersections

`ProperRayFinitePrefixes.lean` applies the accepted compact-path prerequisite
to the restriction of the same original curve to `[t_n, t_n+1]`.
The endpoint values are distinct, and the next endpoint is identified using
the recurrence above. Each resulting injective arc lies in that exact old
window image.

An induction pastes a finite arc prefix into one compact injective path.
The separation lemma excludes any later noninitial arc point from the previous
prefix. Applying the same argument to shorter prefixes proves that two
different arcs intersect only if adjacent, and then only at their common
endpoint with their actual path parameters equal to one and zero. No uniqueness
of arcs or global orientation is assumed.

### Pasting, continuity and properness

`ProperRaySlabs.lean` places the nth chosen arc on the closed new slab `[n,n+1]`.
Although the defining floor function switches pieces at integer points, the
proof identifies the two formula values there with the common endpoint.
The locally finite closed cover by the slabs then proves continuity. The
half-open floor representation, together with the preceding intersection
classification, proves injectivity.

`ProperRayClosedPasting.lean` constructs a genuine compact neighbourhood at
each target point from its original real chart. Escape and `t_n >= n` ensure
that only finitely many new slab images meet that neighbourhood. For every
closed subset D of the new source, the image of D is a locally finite union
of images of compact sets `D intersect [n,n+1]`. It is therefore closed.
The resulting continuous closed injection is proper. No properness of the
old curve is used as an extra assumption; the stated compact-escape condition
is the input throughout.

### Exact strict tails

The forward inclusion follows from each arc's containment in its old window
and monotonicity of `t_n`. An image point at new parameter greater than n
cannot equal `gamma(n)` by new-ray injectivity; its old time is therefore
strictly greater than `t_n`.

For the reverse inclusion, `gamma((n,infinity))` is open by the real-coordinate
openness theorem, while `gamma([n,infinity))` is closed by the preceding
closed-map proof. The old strict tail avoids `gamma(n)=c(t_n)` by the last-visit
property. It is preconnected and meets the open new tail at `gamma(n+1)`.
The same separation argument places the whole old tail inside the new tail.
This proves equality, not merely cofinal inclusion or one selected tail.

### The pointwise reader

Choice selects an old representative in the additive unit window for each
new-ray point. At integer points it selects the exact `t_n`. No continuity,
monotonicity or differentiability of this reader is asserted.

The lower bound `theta(r) >= t_floor(r) >= floor(r)` makes the reader tend to
infinity. Its additive-window upper bound and monotonicity of the `t_n` bound
it on each bounded new prefix. Those two estimates prove the divergence
equivalence for **arbitrary** sequences, not only monotone sequences. These
are precisely the two estimates needed to use physical quantities at their
original parameters without assigning new-parameter derivatives.

## Audit coverage

The contribution manifest `ci/lean/contributions/proper-ray-270.json` owns six
implementation roots and one exhaustive Audit root. The Audit publicly imports
and `import all`s all six origins, enumerates every actual-origin declaration
including private/generated declarations, and recursively checks its axioms.
Its explicit allowlist contains only `propext`, `Classical.choice`, and
`Quot.sound`.

The source specifies 67 required public heads: 47 theorems, 18 definitions,
one inductive declaration and its constructor. It also specifies 14 literal
axiom-guard heads and expands all 18 required definition bodies. It checks
actual owner, declaration kind, public export, complete elaborated types,
complete contract bodies, and duplicate/missing inventory entries. The
`ExactProperRay` constructor and all of its fields are included. These are
properties of the inspected audit program; they are **not a claim that its
runtime output has been obtained**.

The only project dependencies outside the six owned implementation modules
are `NativeCurveLocalFullness` and the three compact-path implementation
modules. Their further imports are Mathlib. Thus the relevant project closure
is ten implementation modules plus the proper-ray Audit, without the large
Floer/PDE closure. An exact-source fresh check of the contribution should be
substantially smaller than a general continuation build.

No proof source or gate has been changed by this review. A text scan is not
a replacement for running the exhaustive audit against the actual elaborated
declarations.

## Evidence still required

This review did not locate a tracked accepted proper-ray compiler/artifact
packet. Merely finding these sources on `main`, or their `#guard_msgs` text,
does not supply one. Keep the action Open until the owner or coordinated
validation support supplies fresh strict elaboration of the six implementation
roots and Audit, the complete raw audit transcript, and source/output/input
bindings for those exact bytes.

After those checks, the source-level contract has no missing adapter and no
new premise to charge. Promotion would reduce the current unfinished count
by exactly **one**, credited to the existing proper-ray author with this
session's independent support review. The several analytic users of that
theorem retain their own unfinished inverse, convergence and coverage inputs.

## External alternative and manuscript terminology

The current external `google-deepmind/formal-papers` main was independently
checked with `git ls-remote` and remains
`7308d778fb017668cbed66cd6ebb2cd693f6d181`.
Its genuine theorem
[`homeomorph_real_of_noncompact_connected_openArcCover`](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Topology/Manifold/OneManifold/NoncompactLine.lean)
classifies a connected, second-countable, Hausdorff, noncompact space covered
by open real arcs. It is not marked as a megatheorem in the inspected source.
It would still require constructing the suitable countable open neighbourhood
of the old path and proving exact old-tail/reader properties. The existing
project implementation proves those original properties directly, has a smaller
dependency interface, and already contains the required adapter. Replacing it
with the external classification would add work. No external import receives
reduction credit.

The manuscript should use **proper ray**, **open embedding**, **last visit**,
**compact arc**, and **strict tail**. These are standard terms or explicit
elementary constructions. The original-time selector should be introduced as
a pointwise choice with the stated bounds; neither "reparametrization" nor
"change of coordinates" should suggest a continuous invertible map of old
and new parameters. The displayed equality of strict tail images is the
mathematical content required by the downstream collars. No change to the
proof's Hamiltonian or coefficient conventions follows from this topology
review.
