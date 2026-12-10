# Relative homotopy regularity: source and acceptance boundary

Action: `continuation-analysis--parameter-regularity`.
Coordination claim: https://github.com/gexahedron/unit-vector-flows-lean/issues/221.
Base: `717b24503cb7d36351ad7780c12c8680666de581`.
First source checkpoint: `80d87a341c17c1511901e2870c95770c2465f412`.

## Mathematical contribution

For countably many original joint equations F_j : ((X_j × ℝ) × P) → Y_j,
with one common Banach parameter space P, the selection module applies the
existing Fredholm parametric-transversality theorem at positive-neck zeros,
then countable Baire intersection. It constructs one parameter in any
preassigned nonempty open set (in particular any positive-radius ball).
Every positive-neck zero in every supplied chart has a surjective
state-plus-neck derivative at that same parameter.

The identity face is handled separately by the original state derivative.
Inserting zero neck velocity proves state-plus-neck surjectivity. The native
consumer requires the chart cover only at strictly positive neck.

The native representation records the literal original zero, map, neck,
relative parameter, a neck-preserving source equivalence, a target equivalence,
and the exact conjugacy to the original native operator. A topological zero
homeomorphism alone does not establish this derivative identity.

Product reassociation is the canonical linear isometry, with literal section
and fixed-parameter derivative identities. The parameter space is arbitrary;
it may be the original pair of independent Hilbert directions used by the
moving family. The proof never silently replaces that pair by one direction.

The index module proves directly from the actual derivative that adding the
one real geometric direction raises the Fredholm index by one. Surjectivity
therefore forces state index at least -1. State index at most -2 excludes
zeros in the same fixed-relative-parameter equation. No translation quotient
or bubble classification is asserted.

## Original prerequisites and remaining attachment

| Original predecessor | Input used here | Remaining geometric work |
| --- | --- | --- |
| parameter-data | One externally fixed common parameter and original families | Construct/attach selected H_{τ,c}, support restrictions and fixed faces |
| parameter-sections | Joint smoothness of the literal equations at their zeros | Supply actual retained weighted section charts and native derivative identification |
| parameter-fredholm | Fredholm state-plus-neck derivative | Attach the actual relative-family operator at the original weight |
| universal-onto | Existing universal transversality input | Retain its exact selected-family scope |
| parameter-universal-onto | Total derivative onto at all positive-neck zeros | Supply actual relative perturbation directions |
| parameter-chart-cover | Countable positive-neck cover retaining all observations | Supply the actual native cover; it does not cover τ=0 |
| identity-face-regularity | Original native state block onto at τ=0 | Supply the identity-face transfer for all required native solutions |

The abstract native representation's derivative conjugacy is supplied jointly
by the section/derivative identification and chart-cover prerequisites. It is
stronger than the topological cover alone. The current generic consumer does
not construct those geometric inputs. The original blueprint action remains
Open until its actual selected-family attachment is complete.

## Validation

At this source checkpoint, the sources are uncompiled. Local execution went
offline before any Lean proof compilation. The repository's unchanged standard
Lean CI is the intended acceptance route.

The contribution manifest names four implementation roots and one exhaustive
audit root. The audit enumerates all declarations by actual implementation
origin, including generated/private declarations, checks 34 named exported
theorem heads, and permits only propext, Classical.choice and Quot.sound.
A successful compiler/audit transcript and independent exact-source review
remain necessary before acceptance or merge.

No blueprint status, dependency, manuscript text, pinned compiler/controller,
or existing mathematical source was changed.

## Concrete moving-family attachment added after the initial checkpoint

Original.lean now fixes the actual graph/end selection, original retained
cylindrical member, two opposite comparison families and their fixed selected
members, original weight, literal moving lower track, fixed upper brane, and
both full Hamiltonian chord paths. Its section is defined by the original
spatialRelativeSection and its physical map by relativeMovingTube.

The original chart record includes full ends, full sides, and exact lower/upper
tangent-plane equivalences. These clauses are essential: tube/PDE coefficient
readback by itself would permit an unphysical trace source. The corrected
record follows the original native-chart convention. Smoothness and the
completed zero equation are derived from the existing physical realization.

Aggregate.lean derives residual regularity for each supplied original moving
problem and then intersects those residual sets before choosing ONE common
pair of Hilbert parameters. Problems may vary over stages, directions and
full ordered chord pairs while the graph, cylindrical selection and weight
are retained. The final theorem does not assume residuality as an input.

The concrete input packets still require native Fredholmness, universal
surjectivity, a countable positive-neck cover, and identity state regularity.
Completeness of the supplied required-problem family remains geometric input.
Compact fixed-boundary comparisons are outside this moving-family adapter.
The full original blueprint action remains Open.

The expanded audit covers six implementation origins, 45 theorem heads,
nine critical definition bodies, and four structure types with their complete
constructors (62 required public heads total), including explicit elaborated
types and the corrected boundary/trace chart contract. Executable validation
of the concrete attachment and expanded audit is pending.

## Retained native chart construction

Construct.lean now produces the corrected original moving chart from the
existing RetainedMovingReferenceReadout, including its exact original trace
planes, full boundary sides and ends, coefficient realization, tube and
physical centre. Its second theorem obtains that readout from the original
nonnegative-weight and outgoing/incoming spectral-rate certificates. It
adds no Fredholm, onto, coverage or regularity premise.

The final source inventory has seven implementation origins, 47 public
theorem heads, nine critical definition bodies and four structures with
their full constructors (64 required public API heads). The complete
expanded audit and concrete attachment still require compilation.

The saved core-evidence.zip is a narrow earlier acceptance record: five
fresh owned roots (four implementations and their original audit), with
61 actual-origin declarations and 34 public theorem heads. All fresh
compilations passed with warnings treated as errors and stable inputs.
The four repaired implementation source hashes match commit
7666cac95a7484015fbc0554297cdb1e0d3ebb83. Its original four-origin audit is
preserved inside the archive; this evidence does not accept the three
concrete modules or the expanded audit. The archive SHA256 is
fc1e1ba8d5f5071623ec7a81fa238b3db9e06e2782f3fd3358c45abe01563d6b.
