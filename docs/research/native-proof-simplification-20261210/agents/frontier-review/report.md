# Frontier review report provenance

- Author: `/root/frontier_review`, source-audit agent.
- Campaign: `native-proof-simplification-20261210`.
- Reviewed source baseline: `e161c90c`; canonical main and renderer were not edited.
- Scope: read-only source and JSON audit; no builds, copies, agents or model consultations.
- The report below is the agent’s completed final report, preserved verbatim. It does not confer compiler, artifact or whole-proof acceptance.

---

Read-only audit at `e161c90c`, with **615 proved / 155 Open / 9 Conditional**. No edits, builds, copies, agents or model consultations.

### Strong reductions

| Action | Assessment | Replacement and cost |
|---|---|---|
| `collar-coverage--disc-nonstationarity` | **PROVED consequence** | Use the previous reduction’s `E(gε)=2π` at the same class-addition threshold, then `native_tail_nonstationary_of_energy_pos`. No new threshold, selection or adapter theorem. |
| `capped-weights--continuation-moving-track-labels` | **PROVED source-level construction; acceptance reconciliation needed** | Existing generic inclusion and coefficient-view declarations cover the actual translated family, both directions, every profile and limit traces. Avoid the obsolete `Paper.retainedH…` wrapper using `selectedData`. |
| `continuation-analysis--parameter-index` | **CONDITIONAL application of an already proved exact operator formula** | Existing compact/moving geometric derivative theorems already give the same frozen-state index plus one. Retain the unresolved same-H state Fredholm attachment and native Maslov attachment. |
| `continuation-homotopies--end-breaking-recovered-index` | **CONDITIONAL algebraic consequence** | Combine the existing parameter-chain index identity with class addition on the same recovery: `ind(g)−((-1)+1)=μ(0)=0`. No new splice-index estimate is needed. |
| `continuation-homotopies--parameter-gluing` | **Redundant logical assembly** | Its identity/composition conclusion is case analysis on `identity-collar`, `composition-collar` and `composition-coverage`. Its two consumers can use those actions directly. This does not close either collar construction. |

The decisive declarations are:

- [ChargedEndpointExtraction.lean:80](/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1/JainFirst/Unconditional/ContinuationCentralEquationPassage/ChargedEndpointExtraction.lean:80): `native_tail_nonstationary_of_energy_pos`, generic over the original Hamiltonian strip.
- [ContinuationMovingCoefficientLabels/Geometry.lean:69](/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1/JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Geometry.lean:69): exact cylinder preimage; line 76 covers **every physical profile**, line 106 every relative track.
- [NativeView.lean:44](/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1/JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean:44): `coefficientView` preserves the literal map, equation, full ends and density. Lines 59/70 give native/class readbacks; line 99 handles limits on the supplied filter; line 121 is generic in the continuation datum, so accepts `translatedData … T (c₁,c₂)` directly.
- [SectionCompact.lean:311](/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1/JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean:311) and [SectionMoving.lean:315](/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1/JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean:315): exact same-section, fixed-Hilbert-parameter index shift `+1`. The state readbacks are at lines 203 and 206 respectively.

For **end-breaking recovered index**, preserve the original common-threshold quantifier. Class addition’s per-face eventual thresholds must be combined using the existing finite end-breaking carrier—homotopy-count finiteness, end blocks and finite endpoints/stages. Neither class addition nor the chain-index action depends transitively on end-breaking recovered index, local fullness or collar, so this substitution introduces no such cycle.

### Generic constructions with bounded adapter cost

**`continuation-homotopies--identity-collar`: CONDITIONAL generic consequence.**

Once its unchanged prerequisites supply the actual joint native zero chart, same-state Fredholmness and identity-face surjectivity:

1. The input solution already has fixed-state index zero.
2. Surjectivity plus finite kernel and index zero gives bijectivity.
3. The Banach implicit-function theorem gives the locally unique graph `τ ↦ xτ`.
4. Restrict to `[0,ε)`, use the same native readout, and use projection to `τ` as inverse.

Relevant APIs are TauCeti’s `bijective_of_surjective_of_index_eq_zero` and Mathlib `ContDiffAt.implicitFunction`, its centre/readback/local-uniqueness and smoothness theorems. Shrinking within the open set of invertible state derivatives retains fixed-state index zero.

**Cost:** a half-interval/homeomorphism adapter and native-chart transfer; no new analytic premise. There is no existing named theorem assembling the complete native-H statement. `identity-face-count`, its stationary classification and weight-one assertion remain separate.

**`continuation-homotopies--end-breaking-local-fullness`: CONDITIONAL generic consequence.**

Its existing prerequisites already provide continuity, injectivity, recovered state index zero, joint regularity, the actual native zero charts and the `+1` joint index. These give real local coordinates at each supplied curve point. Then:

- [NativeCurveLocalFullness.lean:78](/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1/JainFirst/Analysis/NativeCurveLocalFullness.lean:78), `subtype_image_mem_nhds_of_realCoordinate`, gives precisely the neighbourhood-image conclusion;
- line 119 gives the corresponding open embedding.

**Cost:** transfer the same native zero chart to a one-dimensional real chart and apply the existing curve theorem. Preserve every native-index/chart prerequisite.

### Parameter topology and parity

**`parameter-boundary-topology`: CONDITIONAL generic assembly reduction.**

A safe ordering retains `parameter-convergence-topology` first, then constructs native recovery collars and coverage using that topology. The compactification construction can subsequently apply `FaceCollars.exists_compactification` and return the half-line atlas itself.

Two details must remain explicit:

- The interior for `FaceCollars` is **`τ>0`**. Actual `τ=0` solutions belong to the tagged identity-face summand.
- The identity-face carrier must be finite. Existing `identity-face-count` suffices; composition finiteness and homotopy-count finiteness plus end blocks cover the other summands.

**Cost:** carrier rearrangement, finite-carrier packaging and comparison of the existing metrizable topology with the collar topology through their identical sequential convergence—or direct chart construction in the existing topology. Do not select a second topology and assume equality.

**`parameter-boundary-parity`: generic weighted consequence, with a new adapter.**

Local constancy of the actual weight suffices; full integral-class constancy is unnecessary for this step. Each connected punctured collar has constant weight. Extend that value to its boundary point. The resulting weight is locally constant on the compact half-line manifold. Each weight fibre is clopen and compact, inherits boundary charts, and has boundary exactly its tagged fibre.

`PSS.boundaryEven_of_compactification` then gives even cardinality fibrewise. Grouping the finite boundary sum by weight gives zero in characteristic two.

**Cost:** locally constant extension through collars, clopen-fibre topology transport and a finite grouped-sum lemma. This is not an already packaged weighted-PSS application. Class addition and component-weight readbacks remain necessary for `weighted-boundary`.

### Gaps and rejected shortcuts

- **Keep `continuation-analysis--parameter-fredholm`.** The fixed-K Fredholm theorem does not establish the identical frozen-state operator for every actual `H(T,c)`. The relative-section review explicitly retains that input. Moving it into `parameter-sections` would hide work.
- **Keep the substance of `parameter-convergence-topology`.** It owns designated-limit uniqueness. Boundary classification distinguishes types; it does not identify two different limits. `FaceCollars` assumes uniqueness and arbitrary-sequence tail equivalence.
- **Keep composition recovered invertibility unless its native-chart perturbation argument is supplied.** Class addition gives index zero; joint parameter regularity does not imply fixed-τ surjectivity.
- Existing fixed-T class-local-constancy results do **not** close `parameter-weight-constancy`. The varying-τ native chart and its boundary-preserving homotopy still need attachment.
- No arbitrary `FullConverges` exhaustion, weighted-norm replacement, building-image quotient or loss of tagged multiplicity is justified.

The compact/moving index sources match the original accepted relative-section inventory exactly; the coefficient Geometry/NativeView sources match the preserved autonomous-weight review hashes. Those matches support reuse of the stated declarations, not acceptance of their formerly unfinished broader applications.
