# Relative homotopy regularity: scope and evidence

Action: `continuation-analysis--parameter-regularity` (paper §3.1).
Claim: #221. Contribution PR: #224.

## Current status

The original action remains **Open**. This contribution proves an analytic
selection reduction and attaches it to the original moving cylindrical
families, subject to the geometric predecessors listed below. Compact
fixed-boundary comparisons are outside the concrete moving-family adapter.

The four analytic/core implementations and their original audit have passed
fresh Lean 4.36 compilation with warnings treated as errors and stable
inputs. The three concrete implementations and the expanded seven-origin
audit still require executable validation and elaborated-contract review.
Independent exact-source reviews do not substitute for that validation.

## The selection and index argument

The geometric real neck is part of the differentiated state. The independent
relative perturbation has both original Hilbert components. Existing
Fredholm parametric transversality produces a residual set of parameters
regular at every positive-neck zero of each supplied literal equation.
The proof intersects the countably many residual sets before choosing one
parameter in an open ball of prescribed positive radius.

At neck zero, the original state-only operator is separately assumed onto.
Inserting a zero neck tangent proves onto-ness of the same state-plus-neck
operator. The already chosen relative parameter is retained; no second
selection or nonvanishing relative direction is assumed at the identity face.

Product reassociation is the canonical linear isometry, with literal section
and fixed-parameter derivative identities. The index results apply to the
actual derivative: adjoining one real geometric direction raises Fredholm
index by one, even if its column vanishes or is redundant. Surjectivity
therefore forces state index at least -1 and excludes zeros with state index
at most -2. No strip-translation quotient or bubbling classification is used.

## Attachment to the original moving family

Original.lean fixes the actual graph/end selection, retained cylindrical
member, two opposite comparison families and their fixed selected members,
original weight, literal moving lower track, fixed upper brane, and both
complete Hamiltonian chord paths. Its section is defined by the original
spatialRelativeSection; its physical map is the original relativeMovingTube.

The chart record includes full ends, full sides, and exact lower/upper
boundary tangent-plane equivalences. These clauses correct an incomplete
earlier candidate: tube and PDE-coefficient readback alone did not identify
the original trace source. The earlier physical-fidelity review was withdrawn;
the corrected contract and its actual geometry supplier were independently
reviewed. This correction required no manuscript change.

Smoothness and the completed zero equation are derived from the existing
physical realization. Sard--Smale is applied only on the designated subset
of smooth-core coordinates representing genuine native strips. The cover
does not assume the zero equation, completed-zero recovery, or derivative
transport through a merely topological chart change.

Construct.lean assembles these exact charts from the existing retained native
reference readout, then obtains that readout from the original nonnegative
weight and outgoing/incoming spectral-rate certificates. It preserves the
centre parameter, trace planes, tube, background, coefficient domain and
physical centre. It adds no Fredholm, onto, coverage or regularity premise.

Second countability of the literal weighted strip state is derived from
cobordismFixedBoundary_finiteJointStripW1p_secondCountable. The exact Hilbert
parameter topology uses secondCountableTopology_hilbertParameters. Their
product instances discharge the former per-chart second-countability inputs;
no substitute state space, topology or completion is introduced.

Aggregate.lean derives each original problem's residual regularity set and
intersects them before choosing ONE common pair of Hilbert parameters.
Problems may vary over stages, directions and full ordered chord pairs under
the same graph, selected end data, cylindrical window and weight. Residuality
and the desired fixed-parameter surjectivity are conclusions, not inputs.

The optional Native.lean conjugacy consumer is a generic additional result.
Its exact derivative-conjugacy input is stronger than a topological zero cover
and is not the primary concrete moving-family attachment.

## Remaining original geometric obligations

| Obligation | Exact scope still required |
| --- | --- |
| Actual Fredholm attachment | Literal state-plus-neck derivative at every represented positive-neck native state in the selected original charts, at the retained weight |
| Actual universal onto attachment | Full derivative of those same sections at those same native states, using the original relative perturbation directions |
| Positive-neck countable cover | Exact physical maps and finite-neck neighborhoods; no extension to the identity face by assumption |
| Identity state regularity | Original state operator at every native zero-neck strip, at the same relative parameter; identity charts need not be in the countable positive subfamily |
| Complete required-problem family | All required actual stages, directions and full ordered endpoint pairs must occur in the supplied countable enumeration |
| Compact comparisons | Separate original fixed-boundary attachment and simultaneous selection with any required moving problems |

The original families, selected members, support restrictions, full endpoints
and weight must be retained when supplying these inputs. Nearby claims #170,
#204, #207 and #209 retain their source and action scopes. No blueprint status
is promoted by this contribution's narrower conditional results.

## Audit and evidence

The final manifest has seven implementation roots and one exhaustive audit:
Selection, Reassociate, Index, Native, Original, Aggregate, Construct, and Audit.
The expanded audit checks 47 theorem heads, nine critical definition bodies,
and four structures with complete constructors: 64 required public API heads.
It prints full elaborated types and contract bodies, checks export, actual
origin and declaration kind, rejects omitted/open expressions, inventories
all private/generated originating declarations, and recursively permits only
propext, Classical.choice and Quot.sound.

The saved core-evidence.zip is a narrow earlier acceptance record: five fresh
owned roots (four implementations and their original audit), with 61 actual-
origin declarations and 34 public theorem heads. The four repaired source
hashes match commit 7666cac95a7484015fbc0554297cdb1e0d3ebb83. Its original
four-origin audit is preserved in the archive. This evidence does not accept
Original, Aggregate, Construct or the expanded audit.

Core archive SHA256:
fc1e1ba8d5f5071623ec7a81fa238b3db9e06e2782f3fd3358c45abe01563d6b.

The independent moving-source review binds Original blob
e43e7404b5bb14ca27c6749725f5f528b1f5b6d2 and Aggregate blob
3c7778cd962ad821998212c954a8129ddbaa5612, including the topology-premise
reduction. The separate Construct/Audit review binds Construct blob
c8d740f10d8b1e8b83b6f8a768a0e7c5775aaf98 and Audit blob
c3e1647e57741f6ade50f63c87c98eace0f7fb5a. Authorship exclusions are recorded.

All executable acceptance remains subject to exact-source fresh checks and
independent reconciliation of the resulting types, bodies and evidence.
The manuscript, blueprint, selected upstream objects, and pinned compiler/
controller sources are unchanged by this contribution.
