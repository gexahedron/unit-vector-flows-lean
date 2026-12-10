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
