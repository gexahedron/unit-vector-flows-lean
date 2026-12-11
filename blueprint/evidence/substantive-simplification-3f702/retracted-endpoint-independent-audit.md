# Independent audit of the retracted graph endpoint

## Decision

Using the existing `RetractedEdgeComparison` and `RetractedFiniteCountWitness`
endpoint genuinely removes the demand to turn the independently selected
cylindrical triangle into a strict triangle on the ordinary stage spaces.
That stronger construction is unnecessary for the graph argument.

The direct accepted constructors require no replacement strictification,
square-zero identity, equality of independently selected count matrices,
coefficient-field change, or new geometric witness. They require the same
native triangle and four specifically oriented one-sided retracts. Three of
those retracts are the existing compact endpoint comparisons; the fourth is
the existing moving cylindrical comparison. The native comparisons themselves
remain unfinished geometric work.

There is a separate defect in the current bookkeeping. Several old compact
comparison obligations are concealed in the scope of
`cylindrical-comparison--identify-end-complexes`. Merely retaining that paragraph
while deleting `joint--edge-comparison` would not satisfy the user's atomicity
requirement. That disclosure correction must be recorded separately from the
genuine strictification elimination. A net active-node count must wait for that
correction; it cannot safely be computed as only two newly exposed compact
identity actions without checking their analytic suppliers.

## Sources actually inspected

- `JainFirst/Pairwise/EdgeReplacement.lean`: definition of `ChainRetract` and
  `EdgeComparison`.
- `JainFirst/Pairwise/RawStripExactness.lean`: primitive transport without
  operator-square assumptions.
- `JainFirst/Pairwise/RetractedEdgeComparison.lean`: both exact constructors and
  `RetractedEdgeComparison.torus_acyclic`.
- `JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean`: unchanged native
  stage fields, stage induction, intersection and final graph implication.
- `JainFirst/Pairwise/RawFiniteStageCountEndpoint.lean`: old strict endpoint.
- `JainFirst/Pairwise/HamiltonianImageNativeCounts.lean`: actual native weighted
  count conjugacy and cancellation of the diagonal gauge matrices.
- `JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean`: the
  already constructed selected compact relative round-trip data.
- `JainFirst/Unconditional/ContinuationData/Interfaces.lean` and selected compact
  regularity interfaces: actual compact ordered endpoint families, distinct
  from the seed-only cylindrical data.
- Canonical manuscript, especially the independent endpoint operators,
  compact continuation maps and both based homotopies, and the graph-edge
  replacement argument.
- Active milestones and atomic catalogue: exact current and archived scopes.

This is a source and contract review. It does not claim a fresh Lean build or
an independently authenticated compiler artifact.

## Exact field map

Write `s : S → S` for the ordinary sphere-stage count operator and `t : T → T`
for the ordinary torus-stage count operator. Retain the actual selected
incoming sphere, incoming torus and outgoing sphere count operators

\[
d_U:U\to U,\qquad d_W:W\to W,\qquad d_O:O\to O.
\]

When the sphere block is upper, the actual cylinder is

\[
D=\begin{pmatrix}d_U&a\\0&d_W\end{pmatrix},
\qquad d_Ua+ad_W=0.
\]

Let the existing compact counts be

\[
I_U:S\to U,\ R_U:U\to S;\quad
I_O:S\to O,\ R_O:O\to S;\quad
I_W:T\to W,\ R_W:W\to T.
\]

The notation for the outgoing sphere includes the already required
Hamiltonian transport, as detailed below. Let the moving counts be
`F : U ⊕ W → O`, `G : O → U ⊕ W` and the based moving homotopy be `H`.

`ChainRetract d d'` has `i` from the space of `d` to the space of `d'`, `p` in
the reverse direction, two intertwining identities, and
`id = p i + d h + h d` on the space of `d`. The constructor fields therefore
have the following exact values.

| Constructor field | Required retract | `i` | `p` | `h` | Based identity required |
|---|---|---|---|---|---|
| `sphereIncoming` | `ChainRetract d_U s` | `R_U` | `I_U` | `k_U` | `id_U = I_U R_U + d_U k_U + k_U d_U` |
| `sphereOutgoing` | `ChainRetract d_O s` | `R_O` | `I_O` | `k_O` | `id_O = I_O R_O + d_O k_O + k_O d_O` |
| `cylinder` | `ChainRetract D d_O` | `F` | `G` | `H` | `id_(U⊕W) = G F + D H + H D` |
| `torusIncoming` | `ChainRetract t d_W` | `I_W` | `R_W` | `h_T` | `id_T = R_W I_W + t h_T + h_T t` |

The two intertwining identities in every row are the original chain-map
identities for those exact maps. All six compact map directions are still
needed. No inverse map is inferred from nonvanishing, dimension, or an
abstract statement of equivalence.

The lower-sphere constructor reverses only the block order. It retains these
same four retract orientations, with `D = triangular d_W a d_U` and
`d_W a + a d_U = 0`.

### Why these directions suffice

Assume `ker s ⊆ image s`. The incoming and outgoing sphere retracts give that
property for `d_U` and `d_O`. The moving retract gives it for `D`. The accepted
triangular algebra, using only the actual cross relation, gives it for `d_W`.
The torus retract then gives it for `t`. Contraposition propagates the failure
of the primitive property from the ordinary torus stage to the ordinary
sphere stage.

For a general retract, this transfer is the elementary calculation: if
`d x = 0`, then `d' (i x) = 0`; choose `y` with `d' y = i x`, and obtain
`x = d (p y + h x)`. No differential square is used.

### What disappears

The manuscript currently obtains both based inverse identities for each
compact comparison. The graph argument needs only the three listed above.
The following three identities may be removed from the required proof:

- The identity on the ordinary sphere side of its incoming comparison.
- The identity on the ordinary sphere side of its outgoing comparison.
- The identity on the actual incoming torus side of its compact comparison.

This is a reduction of required homotopy directions, not three deleted active
nodes. Both chain-map directions remain, and the retained one-sided
homotopies still require their native compact parameter families.

Most significantly, there is no demand to produce an off-diagonal map on the
ordinary `S ⊕ T` space and a strict `EdgeComparison s t`. The actual auxiliary
triangle remains on `U ⊕ W`. The existing constructor consumes its four
retracts directly. No strict triangle is hidden in a different record field.

## Hamiltonian transport and coefficients

In the graph application the outgoing geometric sphere is a Hamiltonian image
`A''` of the incoming sphere `A`. This does not identify their independently
selected ordinary operators by equality. If the already required Hamiltonian
strip transport provides an actual count isomorphism

\[
J:S\longrightarrow C_0,\qquad d_0J=Js,
\]

and the compact outgoing comparison has
`I_0 : C_0 → O`, `R_0 : O → C_0`, then the outgoing row is exactly

\[
i=J^{-1}R_0,\qquad p=I_0J,\qquad h=k_0.
\]

Its homotopy is the already required identity on `O`, since
`p i = I_0 R_0`. This factorization neither asks for a new based homotopy on `S`
nor changes the actual selected outgoing datum.

`HamiltonianImageNativeCounts.chordFinalFrameCountMatrix_eq` is an actual
native-count diagonal conjugacy theorem, and `nativeBraneGaugeDiagonal_cancel`
proves that the two gauge diagonals are inverse using unit-valued weights.
Thus Hamiltonian transport does not demand equality of coefficient matrices
or an additional nonvanishing assumption. The existing physical carrier and
character attachments must still be used; the algebraic endpoint does not
manufacture them.

More precisely, that module moves the **lower** brane by the time-one flow of
the **same datum's** Hamiltonian. It does not alone identify the independently
selected count operators for `(P,A)` and `(P,A'')` when the upper sphere is
Hamiltonian isotopic to `A`. The `J` factorization above is a field map
conditional on the required exact sphere-end comparison. Its selected-data
geometric attachment is old work in the endpoint-identification scope and
must be retained explicitly; it is not certified merely by naming the
final-frame conjugacy theorem.

The `RetractedFiniteCountWitness` stage, base carrier, base zero matrix,
coefficient character and terminal Hamiltonian fields are identical in shape
to the old raw witness. The only changed field is the stronger strict edge
certificate. The existing `stage_nonacyclic`, `intersection` and
`jainFirstConjecture_of_retractedGenericFiniteCountWitnesses` use the weaker
certificate already. Supplying the constructor is direct record assembly
after the displayed geometric identities have been proved.

## Atomic-scope audit

### Existing moving identities

The restored catalogue record
`cylindrical-comparison--comparison-chain-maps` explicitly quantifies the two
selected **moving** comparison members. It supplies the `F` and `G`
intertwining identities, not the six compact endpoint intertwining
identities.

The restored `continuation-homotopies` record explicitly gives the identity
on the actual **triangular total space**. It supplies the `H` row, not any
compact based inverse identity.

### Compact identity records

Two catalogue candidates exist for the compact chain-map conclusion:

| Record | Status | Scope limitation |
|---|---|---|
| `continuation-maps--chain-map-identity` | Open | Original ordinary weighted continuation identity; prerequisites are old broad records and need reconciliation. |
| `transverse-test-image--independent-weighted-map` | Open | Actual selected-data finite weighted comparison; its current evidence expressly leaves the operator attachment Open. |

Neither is an accepted selected compact chain-map adapter. The archived
`continuation-homotopies--reverse-forward` is Open and explicitly cylindrical;
it must not be relabelled as a proved compact homotopy.

At the identity level, a minimal precise split is:

1. A universal compact chain-map statement for each of the six directed
   retained compact comparisons at every required graph edge and stage:
   `Phi_K d_in = d_out Phi_K` on the original full chord carriers and with the
   retained native weights.
2. A universal compact based-homotopy statement for the finite indexed list
   of three required based round trips: incoming sphere base `U`, outgoing
   sphere base `O`, and ordinary torus base `T`. The conclusion is the one
   formula `id_B = Phi_reverse Phi_forward + d_B H_B + H_B d_B` for the actual
   corresponding finite counts.

These are universal single mathematical identities, not one node per finite
instance. Actual end carrier/count/weight identification remains a separate
action. The nodes must not assert the counts' finiteness, analytic
compactification, collars or parameter regularity as additional unproved
clauses.

### Why two newly exposed identity records are not yet a complete count

The current scope evidence also explicitly retains compact **analytic** work
inside `identify-end-complexes`:

- `continuation-homotopies--parameter-ordered-levels` says that its moving
  deductions do not claim compact-relative varying-coefficient equation
  passage or matching. Those compact tasks remain Open in endpoint
  identification.
- `continuation-homotopies--composition-uniform-inverse` fixes the original
  selected moving cylindrical members in its assumptions. It is not a
  theorem for the compact relative round trips.
- `continuation-homotopies--end-breaking-uniform-inverse` has the same moving
  restriction.
- The atomic referee separately found the analogous compact total-onto
  gap in the parameter-universal-onto record.

Compact relative data and compact relative Fredholm constructors do exist.
Consequently one should not duplicate already covered work, but neither can
moving-only analytic statements be enlarged silently to cover compact
families. The missing compact analytic conclusions must be exposed or
derived by exact already proved adapters before counting a fully atomic
active graph. The present report establishes the mathematical deletion of
strictification, not a completed audit of all hidden historical compact
analysis.

## Recommended accounting

Record two independent changes:

1. **Mathematical reduction:** remove the strict ordinary-stage edge triangle
   requirement; adopt the accepted auxiliary retracted endpoint; remove
   three unused compact based inverse identities from the paper's required
   argument. Count one eliminated strictification action, with no numerical
   credit for the three homotopy directions unless they were separate active
   actions before the change.
2. **Bookkeeping correction:** expose every pre-existing compact comparison
   identity and analytic supplier that was concealed in endpoint
   identification. Preserve its Open status. Do not describe this correction
   as new work introduced by the reduction, or as work completed by the
   algebraic constructor.

This distinction allows a truthful report even if the corrected visible Open
count rises: the mathematical workload has lost the strictification step,
while the graph has become more accurate about old unfinished work. A claim
of an overall displayed-node decrease must not precede the complete atomic
correction and a count against that corrected baseline.
