# Further remaining-work audit

Date: 11 December 2026. This is a source review of the remaining obligations
after the independently reviewed composition-preglue deduction. It grants
no additional status promotion or retirement.

## The finite composition carrier is retained, not newly assumed

The original composition-preglue contract quantifies over every native
index-zero comparison pair with matching complete chord, including all
outer chord fibres. The finite-carrier input is already part of that
contract. The construction takes a maximum over that entire carrier; it
does not replace it by chosen representatives or a finite sample.

The peer application at `d07d5c89c1fbaf5c796f7d0443dc8e4fffc725c4`,
`JainFirst/Unconditional/HomotopyCompositionPreglue/Application.lean`,
also confirms the exact logical dependency. Its
`OriginalSelectedFibreInputs` keeps regularity on every original native
solution, agreement with its original weighted Fredholm index, the full
fixed-index energy bound, the selected actual ordered extraction and its
single-level conclusion, and unbroken convergence. Its finite-fibre result
uses `finite_native_indexZero_fibre` and `selected_indexZero_subsequence`.
Thus finite sums and the common threshold are elementary consequences of
those same substantive suppliers; this does not prove or remove the
energy, class, index or extraction work. That peer application has no fresh
acceptance from this review; see the exact run limitation in
`external-pregluing-review.md`.

## A weaker endpoint is already proved, but its geometric adapters remain

The manuscript uses comparisons of the property `ker d ⊆ range d` through
counted maps and homotopies. The old formal endpoint's literal
`EdgeComparison` on the ordinary stage spaces is stronger than an abstract
implication of these properties. It is natural to ask whether replacing
that endpoint immediately removes `joint--edge-comparison`.

The algebraic replacement is already available:

- `JainFirst/Pairwise/RetractedEdgeComparison.lean` defines
  `RetractedEdgeComparison` on the independent incoming and outgoing
  count-operator spaces, and proves `RetractedEdgeComparison.torus_acyclic`.
- `JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean` proves
  `RetractedFiniteCountWitness.stage_nonacyclic`, `.intersection`, and
  `jainFirstConjecture_of_retractedGenericFiniteCountWitnesses` for the
  unchanged ordinary stage counts and original generic circulation.
- `ci/lean/contributions/v2-simplification-308c.json` records its fresh
  hosted implementation/audit evidence. No new algebraic implementation is
  needed to reuse these results.

However, the actual certificate requires four concrete one-sided
retracts, all on the original counted operators. In its `sphereUpper`
branch, their types are

```
ChainRetract dU s
ChainRetract dO s
ChainRetract (triangular dU a dW) dO
ChainRetract t dW
```

Here `s` and `t` are the original inserted-stage and torus-stage operators;
`dU`, `dW` and `dO` are the independently selected compact incoming sphere,
incoming torus and outgoing sphere operators. The cylindrical homotopy
provides the third type once its original work is complete. It does not
provide the other three by changing the names of the spaces.

The previous exact original-contract review already identified the added
costs in this route:

1. The outgoing compact brane is the actual Hamiltonian trace image. An
   ordinary-to-outgoing comparison needs the prescribed common-pair time
   gauge and complete chord, labelled-class, weight and operator transport.
   An own-flow straightening that leaves the upper support unchanged is
   not that attachment.
2. The endpoint regularity must concern the same autonomous state operator
   at the retained continuation weight, including stationary solutions.
3. The compact based round trips need their actual counted one-sided
   homotopy identities. Constructing their data formulas does not give
   compactness, corrections, recovery collars or weighted boundary counts.

These are explicit in
`docs/research/v2-simplification-308c/comparison-reduction-round2.md` and
`corrected-work-ledger-round2.md`. In particular, its three compact trips
are based respectively at the incoming sphere, outgoing sphere and
ordinary torus operators. The retained active homotopy contracts in the
present graph concern the original moving cylindrical family. They do
not acquire these compact cases merely from the manuscript's use of the
same argument.

Consequently this audit does **not** claim a new retirement of
`joint--edge-comparison`. The generic weaker endpoint is useful existing
support. Counting its application as a saved obligation without charging
the actual compact comparison producers would repeat the hidden-adapter
error already rejected in the corrected ledger.

## Quantitative and index attachments remain genuine

The composition weighted-error action remains open for the reasons in
`external-pregluing-review.md`, including the exact retained weight versus
relative-scale comparison. A new unweighted autonomous pregluing theorem
does not establish that physical weighted bound.

The remaining numeric-index statements also cannot be replaced by
coefficient-class homotopies alone. The fixed coefficient lower label and
the actual graph-boundary label enter different attachments. Comparing
their boundary-labelled relative classes, and aligning the determinant
frames on the shared complete chord faces, are required before using a
class formula for the literal selected Fredholm index. Stationary-end
constancy or a same-ended index-difference formula does not by itself give
the chain's common attachment. These distinctions also prevent silently
closing bubble-index and recovered-index actions by reusing only an
onto-transfer statement.

The local source review of the variable-equation-passage route is being
recorded separately. No partial equation-passage argument is counted in
this checkpoint's one additional retirement.
