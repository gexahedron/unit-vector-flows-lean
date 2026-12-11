# Derive the homotopy topology from the original punctured collars

## Decision, scope and source baseline

This is a mathematical necessity and source-interface review against
`87902d293203e075fdf8d377aa7db3c0acc51da7`, dated 11 December 2026. It
supports retiring exactly
`continuation-homotopies--parameter-convergence-topology` as a separate
unfinished construction. Its mathematical conclusion is derived below;
it is not discarded. The independent change is **one fewer Open action,
no new action and no promotion of an analytic producer**. Against the
57-Open baseline this particular change gives 56 Open actions. Reductions
owned by other sessions are not included in that number.

The change is an order-of-proof change. First prove the already required
physical reconstruction statements for sequences, using their original
parameter, component, energy and class clauses. Construct punctured
collars in the original native solution topology. Then use the existing
`FaceCollars` construction to realize that physical convergence on the
original compactification carrier. Only afterward interpret the same
reconstruction as coverage of topological neighborhoods.

No compiled H-specific topology wrapper or new Lean acceptance is claimed.
The existing generic topology and map-comparison declarations are cited
with their actual hypotheses. The elementary instantiation, the
subsequence arguments and the explicit preglue comparison below are the
mathematical proof of why a second topology-construction task is
unnecessary. The exact source bindings accompany this review in
`homotopy-topology-source-checks.json`.

## 1. Preserve the complete original contract

The retired statement is:

> On the set of unbroken index-zero parametric solutions with τ ≥ 0,
> together with the composition and interior end-breaking configurations,
> construct a metrizable topology extending the native topology of the
> unbroken solutions whose convergence to each listed point is exactly
> the retained strip-level convergence, with the prescribed parameter
> limits, canonically recentered component maps, energy convergence and
> original class attachment.

Its complete original assumption text must be archived unchanged:

> Use precisely the carrier classified by
> continuation-homotopies--index-zero-boundary-classification. Quotient
> only the autonomous component of an end-breaking configuration by its
> translation, or use its already fixed representative with proved
> representative independence. Do not quotient continuation components
> or translate an entire H_tau strip. Prove uniqueness of the represented
> limit and the agreement with the native interior topology. This action
> does not assume recovery collars or a manifold-with-boundary structure;
> those occur downstream.

The first four sentences remain literal requirements. The final sentence
records the old proof order. The new route proves the same result after
constructing **punctured** collars in the original native stratum; it
does not assume a compactification, a boundary neighborhood, an endpoint
embedding or a manifold structure on the enlarged space. Archiving that
sentence rather than silently deleting it makes the change of order
explicit. No collar hypothesis is added to an upstream analytic producer.

Preserve all seven original direct prerequisites, recursively expanding
only other separately reviewed retirements:

1. `continuation-homotopies--parameter-chain-index-identity`;
2. `continuation-homotopies--parameter-unbroken-convergence`;
3. `continuation-homotopies--parameter-limit-energy`;
4. `continuation-analysis--endpoint-compactness`;
5. `continuation-maps--level-class-conservation`;
6. `continuation-maps--chain-index-identity`;
7. `continuation-maps--fixed-index-energy`.

In particular, the original varying-H equation passage, ordered
extraction, bubble extraction and exclusion, full relative-class
conservation, actual index attachments and energy conservation remain.
Their existence is not inferred from a topology theorem. Neither bounded
energy nor unit-window exhaustion is substituted for no-loss energy
conservation.

### The fixed objects and the physical relation

Fix exactly the original graph, proper stage, selected ordinary datum A,
selected comparisons K₁ and K₂, relative member c*, positive weight,
complete outer chords and all label/cap attachments. Write Hτ for the
same `H_{τ,c*}`. There is no new selection of data, weight, frame,
representative, inverse or correction family.

Let I be the original native set of pairs `(τ,u)`, with **τ ≥ 0** and
actual fixed-state index zero, carrying its original pair topology.
Equality retains τ and the literal compactified map; the remaining
native-strip fields are proofs. Equivalently it is the corresponding
subspace of `[0,∞) × C(Square,M)`. In particular, τ=0 is already in I.
It is not converted into an extra face or removed before the topology is
constructed.

Let F be exactly the original finite tagged union of composition pairs
and end-breaking configurations at positive finite τ₀. A composition
pair contains the two actual continuation strips, not translation
classes. An end-breaking configuration contains the actual central Hτ₀
strip and the autonomous translation class, or the prescribed
representative with the existing representative-independence convention.
The side tag and complete matching chord are retained.

Use `Phys(seq,c)` for the **unchanged full clause conjunction** of the
original strip-level convergence relation: the prescribed limit of τ;
the actual component maps with all prescribed closed-strip chart jets;
the canonical window recenterings at infinite neck and the prescribed
autonomous recentering at an end breaking; total energy convergence for
the actual source and component data; and eventual original class
attachment under the unchanged moving-label, collar and cap maps. Every
other original extraction/convergence clause stays part of that
predicate. This is a geometric predicate on sequences before any
topology on I⊕F has been supplied.

The old uses of `parameter-convergence-topology` in the two preglue
closeness statements were precisely to recover those clauses from the
words “converges in the compactification.” Their proofs can instead
start with those identical clauses. This neither drops energy/class
conditions nor asserts that local jets alone imply full convergence.

### Native countability and finiteness of F do not use the target topology

The square is compact and second countable, and the original ambient
target is metrizable and second countable. The locked mathlib theorem
`ContinuousMap.instSecondCountableTopology` supplies second countability
of `C(Square,M)`. Thus I is second countable, first countable, Hausdorff
and Lindelöf in its original native topology. This is a subspace fact,
not an unproved assertion about the enlarged space.

Composition pairs are products of the original finite rigid K₁/K₂
fibres over the original finite complete-chord carrier. For an
end-breaking face, the original autonomous index-one quotient is finite,
and the original H fixed-state-index-minus-one parameter fibre is
finite. The latter already has a topology-free proof recorded in
`proof-reduction-abd9/homotopy-finiteness-second-pass-review.md`: the
state-plus-τ derivative has index zero and is onto, so the existing
native local zero charts make each point isolated. Every sequence has,
by the unchanged uniform bound, extraction, index classification and
unbroken-convergence input, a native convergent subsequence at a
positive finite τ. An injective sequence would contradict isolation.
That proof expressly does not use the index-zero H compactification or
the finiteness of its added faces.

## 2. Construct punctured collars in I, before compactification

### Original raw curves and their actual indices

Retain the already chosen coherent correction families. The composition
curve is `(τ,g_{b,τ})`; an end-breaking curve is
`(τ₀+σ_{e,R},g_{e,R})`. The unchanged physical equation and finite-energy
readbacks make these actual native solutions. The still-required raw
`capped-weights--continuation-parameter-class-addition` and
`parameter-chain-index-identity` give their actual fixed-state index
zero before any topology conclusion. They do not obtain that index from
the existence of a collar.

The original native-continuity statements apply to these same selected
curves. If those direct applications have been retired separately,
preserve their complete frame, equation-continuity, inverse, remainder,
jet and same-correction prerequisites. No pointwise replacement of the
correction family is allowed.

### Composition

The τ coordinate makes the composition curve injective. At every one of
its sufficiently late points, the original native joint zero charts
and the regular state-plus-τ derivative give an open real coordinate in
the full native curve. The already proved
`NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates` therefore
makes the original curve an open embedding. The original codrestriction
argument `IsOpenMap.subtype_mk` restricts the image to the index-zero
stratum. No global openness or local constancy of the index stratum is
assumed. This is the same argument already recorded for composition
coverage in the baseline evidence.

All sufficiently late points have τ>0. Hence this open image in the
positive-parameter native locus is also open in the entire original I.
The reciprocal of τ gives the required homeomorphism from a punctured
interval `(0,ε_b)` onto its open image in I. No endpoint has yet been
added.

### End breaking: proper escape in the native topology

Let Y be the locally-real locus of the full positive-parameter native
solution space, or equivalently the union of its open real chart
neighborhoods. The existing
`Gluing.isOpen_setOf_locallyReal` and
`exists_isOpenEmbedding_real_of_locallyReal` make Y open and locally
real. Each original raw index-zero point has such a chart by the
unchanged parameter-section/native-zero-correspondence and regularity
inputs, so the raw curve lies in Y for large R. Its parameter is positive
because `τ₀+σ_{e,R} → τ₀>0`. This choice avoids assuming that an entire
index stratum is open or that its index is globally locally constant.

The raw curve escapes every compact subset of this native locus Y
**without using a compactification**. Otherwise choose `R_n→∞` whose
raw points remain in a native compact set. A subsequence converges
natively, hence its actual maps converge in `C(Square,M)`. The unchanged
physical-jet input also gives a compact-window reading of the same
maps, shifted by the prescribed escaping physical neck, to the
nonstationary autonomous component v. This is impossible by
`ContinuationLimitUniqueness.not_interior_and_negative_reading` or
`not_interior_and_positive_reading`.

Those theorems quantify an arbitrary sequence of compactified maps.
They have no fixed-datum source-strip hypothesis, no source energy
premise and no compactification topology. Their proof evaluates the
native uniformly convergent maps at points tending to an infinite
column; the shifted limit must be constant in s, contradicting
nonstationarity. They therefore apply to the actual varying Hτ maps.

Apply the **original complete** `generic-topology--proper-ray` contract
to the raw curve, with the initial time translated as already prescribed.
It supplies an injective continuous proper ray with open positive-ray
image, exact cofinal equality of old and new tails, and the original
pointwise physical-neck readback. The ray consists of exactly the same
raw corrected points, all of actual index zero. Its image is open in Y
and hence in the full native solution space. Codrestriction to I by the
same `IsOpenMap.subtype_mk` argument used for composition preserves its
open embedding. Its reciprocal parameter gives a punctured collar in
I. Neither an endpoint embedding nor coverage is a premise.

The proper-ray producer is not declared proved by this review. Its
status and acceptance are owned separately. A merely proper curve,
without its stipulated exact-tail/readback conclusions, would not
suffice here.

These constructions give literal `FaceCollars I F`: positive radii,
open native images, and homeomorphisms from punctured real intervals.
The construction needs no local-real assertion at τ=0, because it only
uses real coordinates along the positive-τ collar images.

## 3. Prove physical forward convergence and every-tail reconstruction

### The full raw forward limit is independent of topology

The raw forward convergence deduction already recorded in
`further-proof-reduction-7257/homotopy-energy-and-collars-review.md`,
section 1, can be used before its later endpoint-embedding discussion.
Its input and conclusion are physical. Keep the entire argument:

- Raw physical jets identify the prescribed central/autonomous
  components or the two canonically positioned comparison components.
- Original raw class addition, the actual chain-index formula and the
  uniform fixed-index bound apply to these same raw solutions.
- Every divergent physical-parameter sequence has a subsequence with the
  retained ordered extraction, matched full chords, complete class
  accounting, bubble exclusion and the original low-index classification.
- In an end breaking, a positive-mass window of the prescribed
  nonstationary v cannot lie outside every retained centre: the original
  exhaustion is quantified over every positive tolerance. A retained
  centre is within bounded distance; a bounded-offset subsequence and
  the existing map comparison identify its autonomous translation
  class with v. The central map is unchanged. This step uses exhaustion
  to capture a component, not to assert no-loss total energy.
- `parameter-limit-energy` supplies full source energy convergence for
  that same extraction; `parameter-limit-classes` supplies the original
  eventual class identity. Both remain required, with their full moving
  boundary and curvature clauses.

Applying this to a subsequence of every divergent raw-parameter sequence
gives the full raw forward physical limit. For each of its explicit
convergence clauses, a sequence violating that clause would have an
extracted subsequence satisfying it. There is no inference of physical
convergence from local jets alone and no invocation of a target
compactification in this step.

For composition the canonical two window readings identify the two
retained levels directly, including stationary distinguished levels.
Only autonomous end components are ever compared up to translation.

### Physical convergence implies membership in every raw tail

Start with an arbitrary native sequence satisfying `Phys(seq,f)` for a
fixed original face f. The reviewed H preglue comparisons use the full
physical clause conjunction: local component jets, the canonical
positions, full energy convergence and full-chord pinning give
whole-square supremum closeness to the exact retained preglue. The
relevant varying-data proof is recorded in
`proof-reduction-007b/homotopy-review.md`; its fixed-K wrappers are not
misrepresented as varying-H theorems.

For composition, retain the literal original `τ_n→∞`. The unchanged
`composition-coordinates` gives the original weighted source state with
small continuous values. The original full physical residual readback
makes it a zero of the same section at that τ, and the original
small-value uniqueness identifies it with the retained correction.
Thus the native point is exactly `g_{b,τ_n}` eventually. For every fixed
old physical bound M, it is in the old raw tail `τ>M` eventually.

For end breaking, apply the accepted physical phase normalization to
the same compact autonomous reading. It gives the original normalized
necks `R_n→∞`, leaves `σ_n=τ_n−τ₀` unchanged, and puts the point in the
original phase domain with phase zero eventually. The unchanged
`end-breaking-coordinates` gives the original state in its original
weighted completion. The full regional equation readback gives an
actual zero in `ker λ_R × ℝ`; the original small-value/small-σ uniqueness
identifies that zero with the one retained correction. It is therefore
in the original raw tail `R>M` eventually for **every** M.

This is precisely the exact reconstruction part of
`proof-reduction-0afad-final/homotopy-coverage-review.md`, before its
closure/bad-sequence neighborhood argument. It does not require the
topology used in that later argument. In particular, the full residual
readback at the nonsolution preglue is still owed by the original frame
and section producers; a solution-centred zero equivalence is not
substituted for it.

Transfer the every-old-tail statement to every punctured-collar tail.
For composition this is the original reciprocal τ parameter. For end
breaking it is the exact two-way tail cofinality of the original proper
ray. No continuity of the pointwise old-neck reader is needed.

### Membership in every collar tail implies the same full physical limit

A sequence eventually in every tail of the same punctured collar has
unique collar parameters tending to zero. Composition gives its
original τ tending to infinity. In the end case the proper-ray
readback and its prescribed divergence equivalence give original
physical necks tending to infinity. Every point is literally the same
old raw correction at its readback parameter. The full raw forward
physical limit just proved applies to that sequence.

We have thus proved, before constructing a topology on I⊕F,

`Phys(seq,inr f) ↔ ∀ δ>0, eventually seq_n ∈ κ.tail f δ`.

It is an every-tail equivalence, not coverage of only one collar image.
No compact prefix is removed from an as-yet nonexistent boundary
neighborhood, and no neighborhood assumption has entered the proof.

## 4. Uniqueness of represented physical limits

The generic collar theorem requires uniqueness. It must not be supplied
by assuming that the desired topology is Hausdorff. The following
argument proves it on the original carrier.

### Unbroken and composition cases

Two unbroken physical limits have the same finite τ and the same
central map, by uniqueness of local limits.
`ContinuationLimitUniqueness.central_map_unique` has exactly an
arbitrary compactified-map sequence as its input. Equality on the finite
strip extends to both infinite columns, so the complete endpoint paths
agree. The native solutions at the same τ are equal by proof
irrelevance, as in `continuation_eq_of_map_eq`.

Two composition limits use the same canonical shifts `−τ_n` and `τ_n`
of the same source maps. Uniqueness of those local limits identifies
both actual K₁/K₂ maps, hence their complete middle chord and their
original tagged pair. No component is translated or replaced.

A composition limit cannot coexist with an unbroken or end-breaking
limit: it requires `τ_n→∞`, whereas the latter require a finite limit.
An unbroken native limit cannot coexist with an end-breaking physical
limit by the same arbitrary-map `not_interior_and_*_reading` theorems
used for native escape. Section 5 below provides the exact agreement
between physical and native convergence at an unbroken point without
using this uniqueness statement, so there is no circular invocation.

### Two end-breaking limits: compare exact preglues, not fixed-data budgets

Let the same sequence have two finite end-breaking limits. Its τ-limit
is unique. The unshifted central readings agree, by `central_map_unique`,
so both central maps are the same actual Hτ₀ solution. It remains to
identify the side and the autonomous translation class.

Use the whole-square preglue comparison from section 3 for the first
limit. Its normalized autonomous centre is `a_n=−R_n` or `a_n=R_n`.
The other physical limit has an autonomous compact reading at `b_n`
tending to its prescribed end. The first preglue is exactly the
unshifted central map on its central exterior region and exactly the
translate of its fixed autonomous map on the other exterior region;
only a fixed-width chart splice about the midpoint of 0 and a_n is
different. Both inputs to that splice tend uniformly to their common
complete chord. This is the literal preglue in the original frame
contract, with the actual matching chord.

The sigma-dependent tube does not obstruct the comparison. Its already
adopted witness is `relativeMovingTube` at the original reference τ₀,
and its parameter shear is the identity for **all target points** at
`|s|≥|τ₀|+3`. The test windows centred at b_n eventually lie in that
region. On them the sigma tube at zero equals the same sigma-zero
preglue exactly. No whole-ball derivative or uniform sigma estimate is
being inferred from a zero-section identity.

If the two sides differ, those b_n windows see only a tail of the
central component of the first preglue. Their limiting map is constant
in s. Whole-square closeness transfers that conclusion to the source
maps, contradicting the nonstationarity of the second autonomous
component. Thus the sides agree.

Suppose the centre differences have no frequently bounded subsequence.
Then `|b_n−a_n|→∞`; after a further subsequence the signed differences
tend to plus or minus infinity. At every fixed window about b_n, the
first preglue then converges to a complete chord, constant in s:

- past its autonomous component, this is that component's outer chord;
- between its autonomous and central components, both relevant tails
  approach their original common chord;
- in its midpoint splice, both chart inputs approach that same common
  chord, so the splice does too;
- on its central exterior, the central map is evaluated at a diverging
  source coordinate and approaches the same appropriate full chord.

These conclusions use continuity of the fixed compactified component
maps, the exact exterior/splice formula and the original full-chord
matching. They do not use a fixed-datum density theorem for a varying
H sequence. More explicitly, choose the two longitudinal positions and
one transverse point witnessing nonstationarity of the second
component. The distance between the first preglue's values at the two
translated positions tends to zero in every case above. Whole-square
closeness and the second component reading say that it tends to the
strictly positive distance between those two component values, a
contradiction.

Consequently `|b_n−a_n|` is bounded on infinitely many indices. Apply
the already proved
`ContinuationLimitUniqueness.map_eq_shift_of_frequently_bounded_centres`
to the original arbitrary source-map sequence and its two compact
readings. It identifies the actual autonomous maps up to one constant
translation. `full_chords_eq_of_map_eq_shift` identifies both complete
chord paths, and
`stripPoint_eq_of_frequently_bounded_centres` identifies the same
original translation-quotient point. This is exactly the quotient
permitted in the old topology contract. If a fixed representative is
used instead, invoke the original phase/representative-independence
convention; the central H strip is never shifted.

Any explicit class tag is also unique: the same source classes are
eventually equal to each proposed limit's attached original class, so
the two attached classes agree. No area-only or enlarged-label
injectivity claim is used.

This proves `huniq` for the whole designated I⊕F. In particular, the
fixed-D `ContinuationLimitUniqueness.Native` and `EndAccounting`
wrappers are **not** instantiated with a varying-H source sequence.

## 5. Agreement with the entire original native stratum

The required equivalence at an unbroken point is

`Phys(seq,inl u) ↔ Tendsto seq atTop (nhds u in I)`.

Do not silently apply `parameter-unbroken-convergence` outside its
original extracted-subsequence hypothesis. Both directions follow
using it on precisely such subsequences.

For physical-to-native convergence, take any subsequence. The unchanged
uniform bound and extraction/classification inputs give a further
retained subsequence. Its finite τ and unshifted local central map are
already fixed by the given physical convergence, so its central native
solution is exactly u. This has actual fixed-state index zero. The
original low-index classification therefore excludes the alternative
consisting of a central index-minus-one strip and a nonstationary
autonomous index-one strip. Infinite-neck composition is excluded by
the finite τ limit, and bubbles are excluded by the unchanged original
input. Thus the retained extraction has exactly its one central
index-zero level. The original `parameter-unbroken-convergence` gives
native convergence of that same subsubsequence to u. If the original
sequence failed to converge natively, a subsequence outside one native
neighborhood of u would contradict this conclusion.

For native-to-physical convergence, take any subsequence and make the
same retained extraction. The parameter limit is the original finite
τ of u. A nonstationary autonomous end reading is incompatible with
the original global `C(Square,M)` convergence, by the already proved
arbitrary-map `not_interior_and_*_reading` theorems. Hence the extracted
limit is unbroken. The central map is exactly u, by ordinary uniqueness
of the native map limit. The extraction, original
`parameter-limit-classes` and original `parameter-limit-energy` then
give every physical clause along that retained subsubsequence.

The original class-conservation contract has no fixed-class hypothesis:
it gives eventual source-class equality after a further subsequence of
any retained matched extraction, keeping the selected levels. It
therefore applies even if the approaching native sequence initially
visits different classes. The energy theorem applies on that same
class-aware extraction and uses each component's actual datum. To
obtain each physical convergence clause for the entire sequence, a
failure of that clause supplies a bad subsequence; its retained
subsubsequence just constructed contradicts the failure. For jets this
argument is applied to each fixed chart, compact test set, derivative
order and tolerance. No unproved universal diagonal extraction is
required. For class equality it is the corresponding eventual/discrete
criterion.

This proof includes τ=0 because τ=0 remains in I. The original boundary
classification and native relative-boundary section charts have their
unchanged scope. No new identity collar or local-real assumption at
zero is introduced. This also supplies the native convergence used in
section 4's unbroken/end exclusion, independently of any topology on
I⊕F.

## 6. Apply the existing topology construction

Use the `FaceCollars` κ constructed in section 2 and the literal Phys
predicate. The following existing declarations in
`Unconditional/Gluing/CollarAssembly.lean` apply directly:

| Declaration | Actual input supplied here | Conclusion used |
| --- | --- | --- |
| `FaceCollars.topology` | Punctured homeomorphic collars with open images in I | A topology on the exact I⊕F carrier |
| `isOpenEmbedding_inl` | Those same collars | Exact original native subspace topology, including τ=0 |
| `tendsto_iff_conv` | Section 5 and the every-tail equivalence of section 3 | Interior-sequence convergence is exactly Phys |
| `firstCountableTopology` | Original I first countable | The enlarged space is first countable |
| `t2Space` | Exact convergence equivalence and section 4's huniq | Hausdorffness |
| `seqCompactSpace` | Finite original F and extraction of a physical sublimit for every I-sequence | Sequential compactness |
| `compactSpace` | Original I Lindelöf, finite F, sequential compactness | Compactness |
| `isOpenEmbedding_closedCollar` | Those same collars | Each extended half-open collar is an open embedding |

Every I-sequence has the required physical sublimit by the original
uniform fixed-index bound, a subsequence with τ convergent in the
extended nonnegative interval, and the unchanged extraction, matching,
class, index, bubble and no-loss-energy inputs. This is the original
low-index classification on the same carrier, not a new compactness
assumption.

The convenience theorem `FaceCollars.exists_compactification` also
constructs a half-line atlas from a locally-real I. We deliberately use
its component theorems instead: the original I contains τ=0 and is not
asserted to be locally open-real there. No atlas is needed to obtain the
retired topology statement, and no identity-face modification is needed.

### Metrizability is an exact existing countable-cover application

The range of the native embedding is open and second countable. Each
`closedCollar f` is an open embedding of `Ico 0 (radius f)`, hence has
open second-countable range. The native range together with those
finitely many ranges covers I⊕F. The locked mathlib theorem
`TopologicalSpace.secondCountableTopology_of_countable_cover` therefore
gives second countability of the whole space. The just-proved compact
Hausdorff property gives regularity, and the existing
`TopologicalSpace.metrizableSpace_of_t3_secondCountable` gives
metrizability. This uses neither a new smooth boundary atlas nor the
false implication that compact Hausdorff first-countable spaces are
automatically metrizable.

Alternatively, the native countable basis together with the sets
`{f} ∪ κ.tail f (1/(n+1))` is an explicit countable basis. The
countable-cover theorem avoids even having to formalize that elementary
basis argument again.

The exact strip-level equivalence is established for every unbroken
sequence, not just for the subsequences used to prove existence of
limits. For mixed sequences of unbroken and tagged points, the finite
Hausdorff face set has the evident unique extension: a subsequence of
face points can converge only if eventually equal to the represented
face, while the unbroken subsequences obey Phys. No extra limit type is
introduced.

## 7. Original coverage, boundary charts and dependency rewiring

In the constructed topology, every `closedCollar f` has open image by
`isOpenEmbedding_closedCollar`; its smaller tails are neighborhoods of
f. Thus the original nearby-native-point coverage conclusion follows
from the same exact reconstruction and the constructed topology. Every
old physical tail corresponds to a cofinal collection of these same
neighborhoods. The original endpoint embeddings and boundary-chart
conclusions follow in the same topology, rather than being assumed to
construct it. Identity charts at τ=0 remain the original relative
parameter charts already supplied downstream; τ=0 native topology is
unchanged by the open native inclusion.

### Exact baseline graph changes

At the source baseline, the only direct consumers of the retired
topology action are:

- `continuation-homotopies--composition-closeness`;
- `continuation-homotopies--end-breaking-preglue-closeness`.

For each, remove the topology ID, retain its other original needs and
insert all seven original topology needs listed in section 1. Its
physical estimate and all its data remain unchanged. State its
convergence hypothesis using the same Phys clause conjunction until
the topology is assembled. This is the one necessary change to proof
order; do not retain text that assumes an independently supplied metric
compactification at this point.

If the two H coverage actions are still active, use at **each** of them
the union of their original two prerequisite lists, without depending
on the other coverage action. That union is:

1. `continuation-homotopies--composition-native-continuity`;
2. `continuation-homotopies--composition-closeness`;
3. `continuation-homotopies--composition-coordinates`;
4. `continuation-homotopies--composition-value-uniqueness`;
5. `continuation-homotopies--end-breaking-native-continuity`;
6. `continuation-homotopies--end-breaking-preglue-closeness`;
7. `continuation-homotopies--end-breaking-coordinates`;
8. `continuation-homotopies--end-breaking-value-uniqueness`;
9. `capped-weights--continuation-parameter-class-addition`;
10. `generic-topology--proper-ray`.

The union is needed because a **single** topology is assembled from
both original kinds of punctured collars. Merely deleting topology
from the composition-coverage needs, without retaining the other
face's inputs somewhere at that common assembly, would leave a hole.
The original physical-jet, frame, parameter-section, index and energy
inputs are already in the transitive closure of this union and the
seven topology prerequisites. Keep them there. In particular, don't
drop proper-ray from the composition side merely because τ itself is
injective: the one topology includes the other faces too.

If the separately reviewed 007b closeness and 0afad native-continuity/
coverage retirements have already been applied, recursively substitute
their full original prerequisite unions at the surviving common
consumer `cylindrical-comparison--identify-end-complexes` instead. That
consumer already needs both coverage chains. Record this topology
deduction there, preserve the complete inherited original contracts,
and remove the topology ID by substitution of its seven original
needs. Do not add a replacement topology action or change the statuses
of retained suppliers. The exact migration should be checked against
the integrated graph rather than applied mechanically to another
session's uncommitted file.

The proof order is now acyclic:

1. native H sections, original indices and physical extraction/class/
   energy statements;
2. raw correction families, physical jets, native continuity and
   punctured collars (proper escape proved in I);
3. full physical preglue closeness, original coordinates and small-value
   uniqueness, giving every-tail reconstruction;
4. uniqueness of physical limits and native convergence equivalence;
5. existing `FaceCollars` topology, countable-cover metrizability and
   compactness;
6. original neighborhood coverage and the common downstream weighted
   boundary/complex-identification argument.

No item in steps 1–4 uses the enlarged topology. The original class and
energy producers have exactly their old statements and their old
chosen extraction. The raw class-addition producer remains prior to
raw fixed-index bounds. The endpoint count remains prior to topology
through native index-minus-one compactness. This is a concrete
construction of the previously separate topology conclusion, not a
renaming of that conclusion as an unproved premise of coverage.

## 8. Limits of this reduction

This review does not close the compact nonconstant-end physical
area/class bridge in `continuation-maps--fixed-index-energy`; does not
replace actual H Fredholm indices by coefficient indices; does not
identify independently selected source spaces or phase functionals;
and does not close any extraction, bubble, class, index, inverse,
weighted-coordinate or small-value uniqueness producer. Those remain
exactly where they were unfinished.

The final route needs all the same true analytic work but no independent
realization of the H convergence relation before gluing. The remaining
topological assembly uses declarations already in the repository and
locked mathlib, with the explicit elementary map and subsequence
arguments above. Its original carrier, complete endpoints, class and
energy requirements, autonomous-only translation convention and native
τ=0 topology are retained.
