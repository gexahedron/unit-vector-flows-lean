# Proper-stage bubble index loss from original physical energy

## Exact scope

This contribution concerns one original principal strip and an arbitrary
finite family of actual disc/sphere components. It retains the supplied
ordinary-stage family `P`, original positive `StageWeight` and the actual
derivatives of the same `selectedSection` charts. The source and principal
strip have the same complete ordered Hamiltonian chord paths.

The final strict source and exhaustive axiom checks are recorded in
`selected-stage-bubble-index.json`. The broader multi-principal-component
action `ordinary-index-two-bubble-control` remains open.

## Actual index and component costs

The retained translation vector belongs to the kernel of the retained
principal derivative. At a nonstationary strip it is nonzero. Fredholmness
and surjectivity of that same full derivative therefore give positive
index; surjectivity alone gives nonnegative index at a stationary strip.

The existing `AllStripsRegular` proposition covers every strip, including
stationary strips, with exactly this retained linearization. For the single
member `P` selected by `mixedRegularityAll`, its conclusion supplies the
regularity hypothesis at the same original `StageWeight`. The stationary
clause is supplied by the already proved `stationaryRetainedRegular`; no
new member or weight is selected here. See
[AllStrips.lean](../../JainFirst/Unconditional/StageRegularity/Main/AllStrips.lean).

The class module embeds each original lower or upper disc class into the
original closed labelled group and proves finite-sum compatibility of the
native determinant Maslov homomorphism. The geometry module evaluates
actual stable components: every component has nonnegative Maslov cost, a
nonconstant disc costs at least two, and a nonconstant sphere costs at least
four. A cost-two component must be a nonconstant disc.

## Physical-budget formulation

Write `I(u)` for the index of the actual retained chart derivative and
`mu(c)` for the native determinant cost of an actual component. The existing
same-ended energy identity and the proved component area identities give

\[
E(u)-E(v)=\pi\bigl(I(u)-I(v)\bigr),\qquad
\sum_j\operatorname{area}(c_j)=\pi\sum_j\mu(c_j).
\]

Consequently the physical mass inequality

\[
E(v)+\sum_j\operatorname{area}(c_j)\leq E(u)
\]

implies

\[
I(v)+\sum_j\mu(c_j)\leq I(u).
\]

This input is an inequality about original physical energies. No full class
conservation, assumed index-loss equation, no-neck equality or change of
analysis weight is needed. A separate class-conservation formulation is
also provided for consumers that already have that stronger input.

With a regular retained principal derivative, the consequences are:

- Source index at most one excludes every nonconstant bubble.
- Source index at most two excludes nonconstant sphere components.
- At source index at most two, a nonstationary principal strip excludes
  every nonconstant bubble.
- If a nonconstant bubble occurs at source index at most two, the source
  index is exactly two, the principal index is zero, the principal strip
  is stationary, and its complete chord ends are equal.
- Exactly one physical component is a nonconstant disc of Maslov index
  two; every other physical component is constant. The original physical
  mass inequality is then an equality, as a derived conclusion.

## Alignment with the manuscript

[R45 §3](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex),
`eq:pair-square`, explicitly allows a stationary principal with a
Maslov-two disc on either boundary. These are diagonal faces because the
complete original chord ends are equal, exactly as the new classification
proves. Once the actual faces, marked evaluations, weights and gluing
collars have been attached, their weighted contribution is identified
with the sum of the lower and upper disc potentials. The prescribed
zero-potential calculations then give cancellation among these allowed
faces. The nonconstant disc remains a geometric boundary face.

This contribution concerns the compact ordinary-stage `selectedSection`
operator. The noncompact cylindrical cross-block problem and the
longitudinally varying continuation equations have their own full
operators and parameter indices. Their bubble arguments still require
their actual geometric attachments and regularity; the ordinary
translation-index proof supplies no comparison between these operators.

## Remaining geometric attachment

Ordered principal-level extraction is supplied separately by the upstream
[OrderedLevels.Main](../../JainFirst/Unconditional/OrderedLevels/Main.lean)
theorems. These retain the same family and weight, each principal profile's
complete chord ends and finite energy, and the compact-convergence and
concentration data on one subsequence. The remaining attachment here is
the full stable bubble building: matching consecutive and exterior chord
ends, attaching the actual physical bubble components and stable nodes,
and proving the combined mass budget.
Applying the bubble-index results above to an extracted limit still
requires that full building attachment and its physical mass budget.
They do not replace a finite chain of several principal levels by one
same-ended principal strip. General proper-stage
chain index additivity, the corresponding extracted mass budget and stable
domain/ghost bookkeeping remain separate. Keeping the full bubble-control
action open records that boundary accurately.

The results implement the manuscript's low-dimensional bubble index-loss
argument and its fixed-index energy identity. Independent source review
found no discrepancy requiring a manuscript correction in this scope.
