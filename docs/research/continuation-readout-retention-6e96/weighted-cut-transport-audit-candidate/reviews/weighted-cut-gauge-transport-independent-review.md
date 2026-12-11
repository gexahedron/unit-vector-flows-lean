# Independent source and API review: original-weight cut transport

## Result and immutable scope

**PASS for the mathematical content and inspected primary APIs of the unchanged source at `52d5347e90228b3eb47eaddcec78e61c4d61dbdc`.** The exact source and target partitions, both distinct defect identities, and all four gauge bounds have the correct domains, composition order, and constants. I found no concrete source/API blocker in the three proofs. This review does not establish Lean elaboration, successful compilation, a fresh exhaustive audit, or completion of the continuation sliced-inverse action.

The research commit has tree `907abefe682b877bcd106aa6a2824b82ea9d17af` and sole direct parent `875a3bbcc95bdcffddf80827fa4b7b04c6acc480`, with parent tree `0a83e19ecadd9c20f3ada0ae1b086baa30ba9425`. The full source is [GaugeTransport.lean at the reviewed commit](https://github.com/gexahedron/unit-vector-flows-lean/blob/52d5347e90228b3eb47eaddcec78e61c4d61dbdc/docs/research/continuation-readout-retention-6e96/weighted-cut-transport-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/GaugeTransport.lean).

I independently fetched the complete source, authorial review, and provenance, recomputed their UTF-8 sizes, SHA-256 values, and Git blob identities, and read the entire 194-line source. A complete Git-tree comparison visited eight changed tree pairs and found exactly three research additions under `weighted-cut-transport-candidate/`. Every returned tree object was reconstructed and matched its advertised Git object identity. No production source, workflow, manifest, control, or existing path changes in this checkpoint.

| Research object | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `GaugeTransport.lean` | 9,508 | `5dcd1368c9c342c6c821bd5047d325f41c2f9552a0fbbc3e39f3ad6c2e4a8cdd` | `b8b07b2e53ab14d7164240ed880e0176cfc2ee19` |
| `PROVENANCE.json` | 1,399 | `234a70b80d37ca3c25e5bfe92413d2e18d029e2d6a5da6e3bc3ecc3353dd4388` | `0f97db084c03b9f55b676821b8ca0a9f8afbd0d9` |
| `REVIEW.md` | 2,815 | `8e1d80b316fbbd73c4d72d852e4a75fa88acf0162cb6ff5cab52f5976d463fdb` | `572739cb360118b0ff9592112279c1cc329f5911` |

## Exact theorem inventory and retained parameters

The namespace is `JainFirst.Unconditional.ContinuationBreakingSlicedInverse`. There are exactly three explicitly written public theorem declarations, with no public definitions, explicit private helpers, structures, or local instance commands:

1. `component_cuts_gauge_transport`
2. `native_component_cut_gauge_norms`
3. `native_component_cuts_smoothWeightGauge_transport`

These are source-written counts only. They make no prediction about generated declaration names or the actual origin count after compilation.

The first theorem works over real normed spaces and an arbitrary finite index type, with possibly index-dependent local source and target spaces. Its inputs include the original operators `D` and `D₀`, actual continuous linear equivalences `G : X ≃L[ℝ] X₀` and `T : Y ≃L[ℝ] Y₀`, the exact conjugacy, the original local operators, and the original unweighted cut/patch maps. Both partition hypotheses are explicit declaration-local parameters. The proof-only conjugacy premise is likewise explicit; it cannot disappear through section-variable inference.

The native specialization retains the same plane field `P`, exponent `p` with `Fact (1 ≤ p)`, original real weight `δ`, complete coefficient `A`, local spaces, and local operators. It uses exactly the production longitudinal identity
`∀ᵐ z, ∀ v, A z (0, v, 0) = v`.
No new weight, component operator, inverse, phase, boundary plane, frame, geometric packet, or coefficient witness is selected. The theorem is valid for either sign of `δ`; its bounds use `|δ|` and do not require a new positivity premise.

## General transport algebra

Write composition in mathematical order, so `F ∘ H` means apply `H` first. The retained exact conjugacy is

```text
D₀ ∘ G = T ∘ D.
```

The theorem defines exactly the following transported maps:

| Map | Transported expression | Direction |
| --- | --- | --- |
| Source cut | `cut₀ᵢ ∘ G` | Original full source to the same local source |
| Source patch | `G⁻¹ ∘ put₀ᵢ` | Same local source to the original full source |
| Target cut | `targetCut₀ᵢ ∘ T` | Original full target to the same local target |
| Target patch | `T⁻¹ ∘ targetPut₀ᵢ` | Same local target to the original full target |

Thus both partitions are genuine conjugates of the supplied exact identities:

```text
Σᵢ putᵢ ∘ cutᵢ = G⁻¹ ∘ (Σᵢ put₀ᵢ ∘ cut₀ᵢ) ∘ G = id,
Σᵢ targetPutᵢ ∘ targetCutᵢ = T⁻¹ ∘ (Σᵢ targetPut₀ᵢ ∘ targetCut₀ᵢ) ∘ T = id.
```

The proofs apply the supplied partition to `G x` or `T y`, then apply the corresponding inverse equivalence and distribute it through the finite sum. The extensional simplification uses the same `sum_apply`, composition-application, and map-sum interfaces already used in the pinned production `Splice` proofs. It does not require a rearrangement of a noncommutative product or an inverse of a component operator.

For the forward defect, conjugacy implies `D (G⁻¹ x₀) = T⁻¹ (D₀ x₀)`. Substituting the actual patch definitions and using linearity gives exactly

```text
D ∘ putᵢ − targetPutᵢ ∘ localDᵢ
  = T⁻¹ ∘ (D₀ ∘ put₀ᵢ − targetPut₀ᵢ ∘ localDᵢ).
```

For the reverse defect, `T ∘ D = D₀ ∘ G` gives the distinct identity

```text
localDᵢ ∘ cutᵢ − targetCutᵢ ∘ D
  = (localDᵢ ∘ cut₀ᵢ − targetCut₀ᵢ ∘ D₀) ∘ G.
```

The two different factors are essential: inverse target gauge on the left for the forward defect, source gauge on the right for the reverse defect. The source has this order exactly, with the same subtraction signs as the production component-cut inverse theorem.

I checked the proof of the auxiliary pointwise `hOperator` identity: applying `T.injective`, evaluating the given `hGauge` at `G.symm x`, and simplifying the two actual inverse identities has the stated orientation. The reverse proof rewrites the literal `D₀ (G x) = T (D x)` equality. It does not accidentally invert the gauge or replace `D₀` by `D`.

## The actual native gauges and their four bounds

The production definitions retain the moving plane field. The source equivalence is

```text
G = stripWeightGauge δ 0 P p,
```

and the target equivalence is

```text
T = stripWeightTargetGauge δ p.
```

The source gauge acts on all three raw jet slots: it includes the smooth weight ratio and the longitudinal product-rule shear in the derivative slot. The target gauge acts by the bounded weight ratio. Consequently the four asserted bounds are exactly

| Actual map | Bound |
| --- | --- |
| `G` | `exp |δ| * (1 + |δ|)` |
| `G⁻¹` | `exp |δ| * (1 + |δ|)` |
| `T` | `exp |δ|` |
| `T⁻¹` | `exp |δ|` |

The source inverse's continuous linear map is literally the weight gauge with arguments `0, δ`. The target inverse's continuous linear map is literally the target gauge with exponent `-δ`. The proof uses only `sub_zero`, `zero_sub`, and `abs_neg` to obtain the advertised absolute-value constants.

I inspected the defining `equivOfInverse` construction and its symmetry/readback theorems at the pinned Mathlib revision. In that construction the inverse function is the supplied second continuous linear map; symmetry exchanges the two maps, and the forward continuous-linear-map readback is by reflexivity. This supports both concrete `change` steps in the candidate. The source-gauge step additionally occurs in the already existing production smooth-weight inverse proof with the same orientation.

There is no assertion here that a weighted translation is an isometry. The factors account for actual gauge norms, including the source derivative shear.

## Native operator specialization and defect inequalities

The native theorem fixes the actual operators

```text
D  = stripJetOperator δ P p A,
D₀ = stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ).
```

The exact production theorem `stripJetOperator_smoothWeightSplice_gauge` has precisely `D₀ ∘ G = T ∘ D` as its conclusion, with exactly the candidate's argument order and longitudinal hypothesis. The source invokes that theorem directly.

The transformed symbol retains the entire smooth logarithmic correction. Its production almost-everywhere representative is the original full jet symbol minus `stripWeightLogDerivative δ z.1 • j.1`. The candidate does not replace that smooth transition by a piecewise constant directional slope, omit a zeroth-order term, or infer a whole-strip zero residual.

The two completed-operator bounds follow from the exact identities and the operator-norm composition inequality:

```text
‖forward defect‖ ≤ exp |δ| * ‖original unweighted forward defect‖,

‖reverse defect‖ ≤ ‖original unweighted reverse defect‖
                     * (exp |δ| * (1 + |δ|)).
```

The multiplication monotonicity arguments use the appropriate nonnegative operator norms on the other factor. The inequality orientation matches the corresponding production `Splice` norm proofs. No pre-assumed desired small-error estimate is introduced; the right-hand sides contain the actual unweighted defects.

These are local component defect identities and inequalities, not the final smallness budget for the assembled inverse. When they are later used in `exists_onePhaseInverse_of_component_cuts`, the transported target-cut and source-patch norms must also be included in that theorem's sums. The present four norm bounds supply those factors; they do not by themselves prove either final smallness inequality. In particular, the source's forward defect factor `exp |δ|` is not a claim that all forward assembly factors together cost only `exp |δ|`.

The source constructs no local inverse and changes none of the supplied local spaces or operators. Therefore an already fixed local inverse may be reused by a later assembly theorem, but its existence and exact identity are not conclusions of this file.

## Independently checked primary inputs

I fetched the three provenance-listed production inputs both at the candidate commit and at the exact stated base `5cdc32f0f225d0a49e8c075f48a25482bbd55143`. Each pair agrees in every byte, size, SHA-256, and Git blob identity. I also independently fetched the actual norm-bound owner at both refs with exact agreement.

| Production owner | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Splice.lean` | 9,989 | `fd4d1c3301fa0464927ddbbb532e131e3530f64cb39cbd04177bfef0c4ae23ef` | `2a1a06e958d359c697784206e4f234feb3b28a9e` |
| `JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean` | 8,753 | `813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c` | `4ee931071076c2054c4aed0f689faf581bc42d43` |
| `JainFirst/Native/BlockF2WeightGauge.lean` | 20,703 | `a79358d0a9bbb45e59c41417e550f826b61971c4242a09131fbb0ab5034e4df4` | `36730a2403d0408b5456501a45c979ae789fa3a3` |
| `JainFirst/Native/StripAnalysis/StripWeightOperatorTransport.lean` | 7,889 | `1b2240dc729b9f7ded4b0b5a47532fd623ada310f990b1bd9d8b4038f2ff315b` | `46766545ebe0fdf9079fb878aeacaee121c6a3c7` |

The public import chain from `StripSmoothWeightSplice` goes through `StationaryDirectionalStrip` and `StripDirectionalGauge` to `StripWeightOperatorTransport`. I checked those import statements and the actual norm theorem signatures. The norm bound names are thus production public theorems, not names inferred only from the author's prose.

The exact candidate `lake-manifest.json` is 3,474 bytes with SHA-256 `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` and Git blob `91cb985e775b02a98ea5f72c4c696893702c6e03`. It pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. At that immutable revision I fetched [Mathlib/Topology/Algebra/Module/Equiv/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Equiv/Basic.lean), 36,717 bytes, SHA-256 `5ea242bbdfe0b5947303815c18e18cd4f1e0eae0e4b0f8192c8e241c0613172b`, blob `d90974dd5f2b4f1000b964df5a79fcf943ca2549`. The relevant definitions and reflexive symmetry/readback lemmas are exposed there.

This is a bounded direct-API provenance review. It is not a newly executed full transitive import-closure proof or a revalidation of every inherited module's compiled artifact.

## Elaboration assessment and remaining validation

I specifically checked these potential failure points against the pinned sources:

- The continuous-linear-equivalence inverse maps used by the two native `change` steps are the actual supplied reverse maps.
- The exact production gauge identity has the required `D₀ ∘ G = T ∘ D` orientation.
- Both defect proofs retain the correct subtraction sign, local operator, and domain/codomain.
- Finite-sum evaluation and map-sum simplification use the same public interfaces as the existing production splice proof.
- The target/source norm inequalities multiply the intended factor and use a nonnegative operator norm for monotonicity.
- Every substantive proof-only premise is an explicit theorem parameter, including both partitions, exact conjugacy, and the native longitudinal identity.
- The generic statements need no new finite-dimensionality, completeness, sign of `δ`, positive-dimensionality, or inverse premise.
- The file directly imports all of the gauge-defining owner when reducing those definitions. It leaves the production gauge theorem and symbol abstract rather than requiring unrelated opaque definitions to unfold.

No concrete blocker was found by this source inspection. Nevertheless, the actual coercions, section telescopes, implicit typeclass inference, let-normalization, and tactic execution have not been compiled here. The native host was unavailable; no Lean/Lake command, native AST check, fresh audit, or receipt verifier was run for this source. The report records executed immutable byte/hash/tree checks and independent mathematical/API reasoning, not an inferred compiler pass.

The author's source-only provenance and limitations are accurate within this reviewed scope. The file does not construct actual geometric cutoff maps, provide the selected-family attachment, supply nonordinary component inverses, discharge the finite-carrier assumptions, choose the final small-error budgets, or assemble the original physical phase-slice inverse. Those tasks must retain the original data and remain separate. The full `continuation-maps--breaking-sliced-inverse` action remains Open.
