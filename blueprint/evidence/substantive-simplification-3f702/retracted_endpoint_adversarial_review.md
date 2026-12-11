# Adversarial review: use the existing retracted finite-count endpoint

Snapshot: main `a1f74cbc2ea4fdb5ff84fa174f6b5d8f3de3525d`,
11 December 2026. Source review of the proposed adoption of the already
accepted PR #166 modules; no new compilation or geometric acceptance is
claimed by this report.

## Verdict

**The strict `EdgeComparison` construction can be removed from the chosen
proof route.** The accepted `RetractedEdgeComparison` theorem proves the
needed induction directly on the original independently selected operators.
It does not need to turn their auxiliary triangle into a strict triangle
whose diagonal entries are the ordinary-stage operators.

This changes the mathematical goal, rather than bundling the strict goal
into a different record: no remaining theorem asks for that strict triangle.
It adds no new geometric premise relative to the compact endpoint
continuations and their counted homotopies already required in the original
manuscript and explicitly inherited by
`cylindrical-comparison--identify-end-complexes`.

**The compact endpoint maps and homotopies are not thereby proved.** The
restored moving comparison-chain-map and moving total-homotopy actions cover
only the cylindrical moving-boundary comparison. They cannot silently
stand in for the three compact endpoint retractions. Those unfinished
compact identities must remain visible as their own single-statement
actions, with every independently unfinished compact analytic prerequisite
also exposed. The independent atomic reviewer found that current parameter
universal surjectivity, ordered-level passage, composition inverses and
end-breaking inverses have explicitly moving-only scope; their compact
counterparts cannot be treated as proved by analogy. Merely adding two
compact identity nodes is therefore not a sufficient publication audit.
The new route has one fewer genuinely required strictification;
its net displayed open-node count depends on restoring those previously
hidden original obligations. Do not equate the two counts.

## Exact source contract

`JainFirst/Pairwise/EdgeReplacement.lean` defines `ChainRetract d d'` by
maps `i:W->U`, `p:U->W`, `h:W->W` with

`d' i = i d`, `d p = p d'`, `id_W = p i + d h + h d`.

Its theorem `ChainRetract.acyclic` transfers `ker(d') subset range(d')` to
`ker(d) subset range(d)`. It requires no square-zero identity for either
operator. If `dx=0` and `d'y=ix`, then `d(py+hx)=x`; this is the complete
argument. The terminology `Acyclic` in this code names only that primitive
property and should not be read as an assertion that an arbitrary operator
is a differential.

`JainFirst/Pairwise/RetractedEdgeComparison.lean` retains actual auxiliary
operators `dU,dW,dO`, a cross-block `a`, and exactly four such retractions.
For sphere-upper order their directions are

| Field | Target property obtained | Required identity base |
|---|---|---|
| `sphereIncoming : ChainRetract dU s` | ordinary sphere primitive property implies incoming sphere primitive property | incoming sphere `U` |
| `sphereOutgoing : ChainRetract dO s` | ordinary sphere primitive property implies outgoing sphere primitive property | outgoing sphere `O` |
| `cylinder : ChainRetract (triangular dU a dW) dO` | outgoing sphere primitive property implies auxiliary triangular primitive property | actual triangular total space `U x W` |
| `torusIncoming : ChainRetract t dW` | incoming torus primitive property implies ordinary torus primitive property | ordinary torus `T` |

The only triangular identity is `dU a + a dW = 0`. Given the ordinary
sphere property, the first two retractions give it on `dU,dO`; the third
gives it on the total operator. For `dW w=0`, the cross identity closes
`aw` under `dU`, allowing a correction `(-u,w)` in the total kernel. A
total primitive then has second coordinate a primitive for `w`. The fourth
retraction returns to the literal ordinary torus operator. The
sphere-lower constructor uses the analogous already proved argument.
This is the proof of `RetractedEdgeComparison.torus_acyclic`.

There is no equality between independently selected count matrices in
this argument. There is also no unmentioned reverse composite identity.

## Exact maps needed from the existing geometry

Use the manuscript notation `I_j:C_j->E_j` and `R_j:E_j->C_j`, where
`C_j` has ordinary operator `d_j` and `E_j` has selected end operator
`Q_j`. The manuscript currently supplies both based identities, but the
new endpoint uses only the following choices:

| Retraction | `i` | `p` | `h` |
|---|---|---|---|
| Incoming sphere | `R_U` | `I_U` | `k_U`, with `id_U=I_U R_U+Q_U k_U+k_U Q_U` |
| Outgoing sphere | `R_O` | `I_O` | `k_O`, with `id_O=I_O R_O+Q_O k_O+k_O Q_O` |
| Incoming torus to ordinary torus | `I_W` | `R_W` | `h_T`, with `id_T=R_W I_W+t h_T+h_T t` |
| Moving cylinder | actual `F` | actual `G` | actual `H`, with `id_total=GF+DH+HD` |

Both chain-map equations are needed for each compact pair. If the outgoing
ordinary sphere is first expressed on the Hamiltonian image `C0`, retain
the actual count isomorphism `J:S->C0`; the outgoing row is then
`i=J^-1 R0`, `p=I0 J`, `h=k0`. This is a literal conjugation, not an
identification of independently chosen coefficients. Its chord, class,
weight and index readbacks remain part of the existing endpoint attachment.

The current manuscript already uses the independent `E_j,Q_j` construction
in the proof of its cobordism proposition, then compares it to `C_j,d_j`
using compact continuations. Its final stage induction already invokes
only the primitive implication. Thus the active strict `replaceEdge` field
is stronger than the mathematical proof presently written in the paper.

## Original ordinary data and graph conclusion are preserved exactly

`JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean` defines
`RetractedFiniteCountWitness`. Compared with `RawFiniteCountWitness`, its
fields `stage`, `baseNonempty`, `baseZero`, and `finalHamiltonian` are the
same. The only change is the type of `replaceEdge` from `EdgeComparison`
to `RetractedEdgeComparison` on the same two `differentialOver f` operators.
No original chord carrier, isolated-strip carrier, integral exponent,
generic field, character, matrix or terminal Hamiltonian is replaced.

The file already proves `base_nonacyclic`, `stage_nonacyclic`,
`intersection`, and
`jainFirstConjecture_of_retractedGenericFiniteCountWitnesses` for this
exact witness. The last theorem uses the same
`GenericCirculation.circulation G hb` and the same loop/cubic/graph-sphere
reductions. There is no reason to adopt the separate rational-coefficient
variant for this simplification.

`JainFirst/Pairwise/V2ProofReductionAudit.lean` includes these modules and
their public declarations in its origin-aware exhaustive audit, including
the inductive certificate, the endpoint witness and the final implication.
The audit expressly does not assert construction of the geometric
counted-retract hypotheses. This review likewise makes no such assertion.

## Atomic publication conditions

1. Replace the active proved stage-induction/final-route bindings by the
   already proved retracted versions, retaining their conditional nature.
2. Remove the strict `joint--edge-comparison` goal because its conclusion
   is no longer used. Do not relabel it proved: the new route bypasses it.
3. Keep `cylindrical-comparison--identify-end-complexes` as the actual native
   endpoint attachment, with its exact same operators, weights, full
   carriers and chosen continuation maps.
4. Expose the original compact chain-map identities and the three needed
   compact based-homotopy identities as separate universal single-statement
   suppliers. An assertion quantified over the finite retained compact
   comparison family is one action; it need not proliferate per edge or
   direction. The compact homotopy action must not be conflated with the
   separately restored moving total-complex homotopy.
5. Keep all their original analytic dependencies: regularity, finite
   counts, class and weight conservation, compactification, parameter
   regularity, gluing and original end identification. Nothing in PR #166
   discharges these. Where a current node's contract explicitly covers only
   the moving problem, expose its already required but still unfinished
   compact counterpart separately. In particular do not infer compact
   parameter total-surjectivity, compact varying-coefficient ordered-level
   passage/matching, or compact composition/end-breaking inverses from the
   moving-only theorems. The independent atomic prerequisite audit must
   finish before claiming the resulting graph exposes all work.
6. Count removal of the strictification separately from restoration of
   previously hidden suppliers. A reported net reduction must use a fully
   exposed baseline and the fully exposed resulting graph.

Under these conditions this is a genuine proof simplification. It neither
hides the strict construction in the remaining actions nor converts a
missing geometric construction into a premise claimed to be established.
