# Relative homotopy regularity: scope and evidence

Action: `continuation-analysis--parameter-regularity` (paper §3.1).
Claim: #221. Contribution PR: #224.

## Current status

The original action remains **Open**. The contribution now contains the
analytic selection/index argument, concrete consumers and constructors for
both original moving and compact relative families, native coordinate
recovery, and simultaneous selection for supplied countable families.
The exact geometric predecessors and the complete retained-family
attachment remain explicit. No full Jain-conjecture claim follows here.

Four analytic/core implementations and their original audit have passed
fresh Lean 4.36 compilation with warnings treated as errors and stable
inputs. The other seven implementations and the expanded eleven-origin
audit still require executable validation and elaborated-contract review.
Independent source reviews are not substitutes for compiler acceptance.

The pinned hosted validator for the earlier seven-implementation snapshot
is run 48484382016, producer e30dfc526ca98fb56a8a9ca01e00b02477f752f6,
proof source d8941f8f66017af24b1d49c2d91ebff87106a8a6. It does not validate
the later Core, Compact, CompactConstruct or Combined extensions.

## The selection and index argument

The geometric real neck belongs to the differentiated state. The relative
perturbation remains independent. Existing Fredholm parametric
transversality gives a residual set of parameters regular at every
positive-neck zero of each supplied literal equation. Countable
intersection precedes the choice in a prescribed nonempty open set or
positive-radius ball.

At neck zero, the original state-only operator is separately required to
be onto. Inserting a zero neck tangent proves onto-ness of the same
state-plus-neck derivative. The selected relative parameter is retained;
no second selection or nonzero relative direction is used at that face.

Product reassociation is the canonical linear isometry with literal
section and fixed-parameter derivative identities. The index results
apply to the actual derivative: adjoining one real geometric direction
raises its Fredholm index by one even when that column vanishes or is
redundant. Surjectivity forces the state index to be at least -1 and
excludes state index at most -2. These statements do not identify that
analytic index with a native Maslov index or supply bubbling exclusion.

## Original moving families

Original.lean fixes the actual graph/end selection, retained cylindrical
member, opposite comparison families and their selected parameters,
original weight, moving lower track, fixed upper brane, and both complete
Hamiltonian chord paths. Its section is the original
spatialRelativeSection, and its physical map is relativeMovingTube.

The chart record retains full ends, full sides and exact lower/upper
boundary tangent-plane equivalences. These clauses corrected an earlier
candidate whose tube and PDE-coefficient readbacks did not identify the
original trace source. The earlier physical-fidelity review was withdrawn.
The corrected record and its genuine geometry supplier were independently
reviewed. This correction did not require a manuscript change.

Construct.lean assembles that chart from the existing retained reference
readout and then obtains the readout from the original nonnegative weight
and outgoing/incoming spectral-rate certificates. It preserves the centre
parameter, trace planes, dependent tube, background and coefficient domain.
It adds no Fredholm, onto, coverage or regularity premise.

Core.lean derives smooth-core membership from regional representation of
an actual native strip in that same retained readout. The represented core
contains smooth weighted jets; compact support occurs only in a dense
generating subspace and is not required of the native coordinate. The
proof uses the actual finite readout, native smoothness, and the existing
weak-jet identification. Its chart adapter consumes precisely the
constructor's centre-parameter equality, plane equality and tube HEq;
it requires no extra equality of centre-strip records. Its coverage
adapter retains the same index, state, parameter, neck and physical map.

Aggregate.lean derives each supplied moving problem's residual set and
intersects them before choosing one pair of Hilbert parameters. Problems
may vary over stages, directions and complete ordered chord pairs while
the selected graph/end data and original weight remain fixed.

## Original compact families and their simultaneous selection

Compact.lean uses the literal selectedCompactRelativeData of the two
already selected comparisons. Its parameter is one HilbertParameters
space. Full starting-datum chords, fixed embedded branes, their tangent
planes, original weight, tube and finite-neck coefficient readbacks are
retained. Smoothness and native-to-completed zero conversion follow from
the existing compact_section_realizes theorem.

CompactConstruct.lean constructs the chart from FixedSphereProductReadout,
then produces that readout from the original full end-jet certificate at
the retained weight. It retains both readout and chart in its conclusion.
Native smoothness recovers smooth coordinates through the existing local
inverse-function theorem: the actual retained coefficient-domain packet
already supplies the needed vertical-derivative injectivity. The weighted
raw-jet theorem then yields core membership. No additional compact feature,
compact-support condition or regularity hypothesis is introduced.

Combined.lean contains the exact four-field compact geometric packet:
Fredholmness, full-derivative onto-ness, positive-neck native coverage, and
identity state regularity. Residuality and a good parameter are conclusions.
It allows a supplied countable compact family to vary over original sphere
products, boundary manifolds, endpoint paths and retained weights.

After deriving and intersecting compact residuality, the proof pulls it
back along the continuous open first projection from the moving parameter
pair. It intersects this with moving residuality before choosing ONE pair.
Every compact equation uses exactly the first component; moving equations
use both original components. There is no identification of the one- and
two-component parameter types and no per-problem selection.

Second countability of all literal finite-fibre weighted states follows
from cobordismFixedBoundary_finiteJointStripW1p_secondCountable. The
original Hilbert topology uses secondCountableTopology_hilbertParameters.
No replacement state space, topology or completion is introduced.

## Remaining geometric and enumeration attachments

| Attachment | Exact scope still required |
| --- | --- |
| Fredholmness | The literal fixed-parameter state-plus-neck derivative at every represented positive-neck native state, at its original weight |
| Universal onto-ness | The full derivative of that same section at those same native states, using its original relative directions |
| Native countable cover | The same physical maps and finite-neck neighborhoods; the new recovery lemmas upgrade regional native representation to core representation |
| Identity state regularity | The original state operator at every native zero-neck strip, at the same weight and relative parameter; no perturbation direction is required at zero neck |
| Complete retained family | The supplied countable indices must actually enumerate all required fixed comparison slots, both round-trip directions, stages, and full ordered chord pairs |
| Compact predecessor scope | Corresponding compact statements must be attached explicitly; a moving-only predecessor cannot be renamed into a compact theorem |

Existing finiteness suppliers cover the original ordinary, retained-end,
selected compact and full final-frame chord carriers. For each fixed
comparison slot A↔B, a round trip has two chords on its starting datum.
The reverse round trip swaps both comparison families and selected
parameters and uses two B chords. An A-chord × B-chord carrier belongs to
the one-way continuation map and does not enumerate these round trips.
All original choices must be fixed before taking the finite dependent sum;
the type of all families or all Hilbert parameters is not countable.

The peer #207/#208 chart-cover work already owns the required carrier and
cover assembly. Its current source contracts are useful attachment
targets, but a draft implementation is not granted compiler acceptance
here. Final-frame ordinary/cylindrical cases named by the broader original
interface also need their actual retained slots; the PaperContinuation
constructor list alone is not a completeness proof for that interface.

The current paper and #225 reconstruction retain compact fixed-boundary
homotopies. Some child-action prose emphasizes moving families. This
scope discrepancy is recorded in #221, without silently changing a peer's
action, weakening the parent statement or altering the manuscript.

## Audit and saved evidence

The current manifest has eleven implementation origins and one audit:
Selection, Reassociate, Index, Native, Original, Aggregate, Construct,
Core, Compact, CompactConstruct, Combined, and Audit. The expanded audit
checks 67 theorem heads, 15 critical definition bodies and six structures
with complete constructors: 94 required public heads.

It prints full elaborated types and defining bodies, checks export,
actual origin and declaration kind, rejects omitted/open expressions,
inventories all private/generated declarations from the actual origins,
and recursively permits only propext, Classical.choice and Quot.sound.

The existing core-evidence.zip is a narrower earlier acceptance record:
four fresh implementations plus their original audit, with 61 actual-origin
declarations and 34 public theorem heads. Those four source files remain
unchanged. This record does not accept the other seven implementations or
the expanded audit. Archive SHA256:
fc1e1ba8d5f5071623ec7a81fa238b3db9e06e2782f3fd3358c45abe01563d6b.

The first hosted attempt 48480762855 authenticated and restored the exact
successful main checkpoint, then stopped before proof compilation because
two external modules were absent. Its complete compact diagnostic packet
was verified; its inner ZIP SHA256 is
598e41ca11ac91d50c9384a33beff5f2b3466860aee337b1359e3460d90f46c0.
Run 48484382016 adds only a bounded two-module dependency build followed by
full native no-build readmission and the unchanged fresh owned proof gate.
Dependency progress is separate from proof acceptance.

That run passed the two-module dependency warmup and full native import
admission, then failed in Original before strict fresh checks began. The
first concrete diagnostics were missing Pairwise namespace openings and
unsupported projection syntax inside local notations. The subsequent
repair uses the explicit existing projection functions and the missing
namespace openings. It changes no mathematical premise, theorem head,
audit rule, linter setting or quotation-precheck setting. The independent
repair reviews bind all seven affected implementation files.

Final acceptance still requires fresh exact-source compilation, exhaustive
axiom audit, and independent reconciliation of the generated full types,
definition bodies, source hashes and build evidence. The optional generic
Native.lean conjugacy result is not substituted for either physical-family
consumer or the actual chart-cover attachment.
