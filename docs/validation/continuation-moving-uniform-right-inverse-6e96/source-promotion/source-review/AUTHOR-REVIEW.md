# Author source review: fixed-interval moving right inverses

## Scope and status

This is an author review of newly written research source, not an independent review or compiler result. The native host was unavailable; all preparation and byte checks used immutable GitHub files and in-memory JavaScript. No Lean, Lake, native Python/AST, generated-declaration inspection, or fresh receipt verification was performed for this candidate.

The package has four written public theorem heads in three owners, no explicit private helper or public definition, three source-local instance commands, and one proof-local completeness instance. This is a source census only. Elaborated origins and stored bodies must be enumerated exhaustively in a future audit; their number is not predicted here.

## 1. Generic compact-family theorem

The domain and target are fixed real normed spaces, and only the target is required complete. The parameter space is an arbitrary topological space. A compact set K, an operator-norm continuous family D, and an existing bounded linear right inverse at each parameter in K are the full hypotheses. There is no input uniform bound.

For each x in the subtype K, classical choice gives Q(x) with D(x) composed with Q(x) equal to the literal identity. The open set U(x) is defined by
`‖D(y).comp Q(x) - id‖ < 1/2`.
Its openness follows from the pinned `Continuous.clm_comp`, subtraction, and norm continuity. The anchor belongs to this set because its exact right-inverse equation reduces the defect to zero.

The pinned `IsCompact.elim_finite_subcover` returns a finite set t of these same anchors. Every y in K belongs to some U(i) with i in t. Converting the strict half bound to a weak half bound permits direct use of the existing production `JainFirst.StripGluing.exists_rightInverse_of_approx_half`. The returned R has the exact equation D(y).comp R = id and norm at most 2 times the norm of Q(i).

The finite sum dominates each nonnegative summand by the exact pinned `Finset.single_le_sum` signature. Adding 1 gives a strictly positive common M. The proof neither constructs nor asserts a continuous inverse selection.

### Degenerate cases

The argument never divides by the norm of Q(i). The accepted Neumann correction only divides by 1 minus the composition defect, whose positivity is certified by the half bound. In a zero target space, the identity and zero operator coincide, the defect remains zero, and the same correction theorem applies. If K is empty, the finite cover and universal conclusion are vacuous and the positive sum-plus-one bound remains valid. No nonempty or nontriviality premise has been introduced.

## 2. Literal native family

The source space is `StripW1p 0 P p` and the target is `StripLp p`, with P, p, and the actual L-infinity coefficient A fixed. The production theorem `stripJetOperator_directional_eq_sub` explicitly omits finite dimensionality and gives
`stripJetOperator 0 P p (stripDirectionalSymbol A α) =
 stripJetOperator 0 P p A - α • stripGrowingValueL 0 P p`.
Thus constant, scalar multiplication, and subtraction continuity prove norm continuity of exactly the operator whose right inverse is required.

The uniformity theorem assumes target-fibre completeness so the literal Lp target is complete. It applies the generic theorem to `Icc (-δ) δ`, using `abs_le` in both directions. It does not replace δ by a new radius, shrink the interval, impose strict interior inequalities, change the weight-zero completion, or assume Fredholmness merely to infer a splitting. The pointwise bounded linear right inverses are supplied explicitly; the Moving5 corollary discharges that premise.

## 3. Moving5 specialization

The graph, original endpoint family Q and EndMembers certificate, original cylindrical window W, original packet weight certificate, retained selection S, stage s, exclusion proof, regularity parameter, both orientation Booleans, the complete original input/output Hamiltonian chords, and the physical strip u are all passed unchanged.

The original outgoing choice, canonical strip v, lower/upper embeddings, their range witnesses, the family K, the supplied section C, and its existing uniform-weight certificate are defined by the identical original premise/let block. The header comparison is byte-exact after replacing only the theorem name. The original ambient variable/local-notation/instance block is also copied byte-exactly.

The proof invokes `movingEndpoint_originalSection_directional` once with these same inputs and this same C. It keeps its onto result unchanged. For each α it retains the same emitted Fredholm fact, and passes only the existing right-inverse component into the generic fixed-interval result. The sole new local instance is completeness of the finite-dimensional original Fibre, using the inspected nondeprecated `FiniteDimensional.completeSpace` theorem. There is no new geometric assumption, selection, background, Hamiltonian, chart, frame, weight, plane field, or endpoint chord.

The existential M is inside the universal quantification over the supplied C and after its certificate, but before the universal α. Therefore the theorem gives endpoint uniformity for one fixed original section, precisely the requested strengthening; it does not assert a common bound over a collection of independently chosen sections.

## 4. Primary APIs and compatibility

`PRIMARY-INPUTS.json` contains full byte, SHA256, and Git-object identities. The two production analytic owners inspected at the current accepted branch were fetched again at the exact Moving5 parent and matched byte-for-byte. The complete parent lake manifest pins Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and TauCeti aa3cfad1274c06cff25f2b58848498b3c3f68d0f.

A compact-stabilization theorem visible in newer TauCeti was not imported: its candidate owner is absent at the pinned dependency. This package uses the existing repository half-defect theorem and pinned Mathlib finite-cover machinery without changing a dependency. No full transitive closure equivalence has been computed or claimed.

## 5. Exact static checks and residual validation

The three authored source strings were fully reread and hashed; Git blob IDs were independently computed from their UTF-8 bytes. The complete Moving5 premise/let prefix reverses after one theorem-name substitution, and the complete copied variable/context block matches. The three logical new paths and research README were absent at the parent; the unique research branch was absent before creation.

Remaining work is independent source review, a scoped exhaustive audit/parser and manifest if promoted, and genuine Lean elaboration/compilation with all retained source and generated origins checked. The current source is not a compiled contribution. It adds no full splice, phase, kernel-rank, prescribed-target gauge, arbitrary-strip uniformity, or full-action completion claim.
