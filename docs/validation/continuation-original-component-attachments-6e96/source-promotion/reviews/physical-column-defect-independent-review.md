# Independent source and mathematical review: physical-column equation defect

## Decision and immutable scope

**PASS within source, mathematical and inspected API scope. No compiler or fresh acceptance is claimed.**

Reviewed candidate: 2924abccee63b5df6acc993d0f14b6581db2f9a0, tree e5059f63437de40023aa3449f6f0f8d7d890b209, direct parent 713ab1990531560bbc45a1fada355c03c4a6a9c3.

Exact source:

- Path: docs/research/continuation-readout-retention-6e96/physical-column-defect-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhysicalColumnDefect.lean
- Bytes: 5,527.
- SHA256: 7136b18cd76930d39464146eca303e73bad159db5f44726397d1816fcfe6e16d.
- Git blob: 55371c2566f9744832be9a87a6b4c96a268287c1.
- Public theorem: JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_original_physicalPatchedColumnMap_defect_le.

I read the entire source and its provenance, independently fetched the complete immutable source and nine relevant production input files, verified their Git blob identities and native bytes, and checked the complete candidate comparison. It has exactly three research-document additions: this candidate source, README and provenance. No active implementation or controller is changed. The native input copies inspected from proof426544 have exactly the same nine blobs at candidate2924; that equality was established by full public readbacks rather than assumed.

The source contains one explicit public theorem and no explicit private helper, public definition or structure. Its local Fact (1 ≤ 4) instance must remain covered by a future actual-origin audit. I do not infer a generated declaration count before compilation.

Primary candidate: [immutable source](https://github.com/gexahedron/unit-vector-flows-lean/blob/2924abccee63b5df6acc993d0f14b6581db2f9a0/docs/research/continuation-readout-retention-6e96/physical-column-defect-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhysicalColumnDefect.lean).

## Actual contract and quantifiers

The theorem is generic over a real normed vector space E and the literal source and target moving plane fields P and Q. It fixes the original source weight δ, raw coefficient fields M and N in the actual L∞ space on the open strip, and the two almost-everywhere pure longitudinal-slot identities.

It takes one supplied original weighted state v in StripW1p δ P 4 with the literal original kernel equation stripJetOperator δ P 4 N v = 0. It then takes the literal shift a, directional slope α with |α| ≤ δ, and the actual trace-preserving fibre map b from shiftedStripPlanes P a to Q. There is no translation-vector choice, chart choice, phase choice or existential reselection inside this lemma.

For a nonnegative η, its commutator hypothesis is precisely the norm bound on

    D₀ ∘ nativeFibrePatch 4 a b
      − nativeFibreMerge 4 a b ∘ stripJetOperator 0 P 4 (stripDirectionalSymbol N α),

where D₀ is the actual weight-zero target operator with stripSmoothWeightSpliceSymbol M δ. The conclusion is an operator-norm bound on the derivative of the literal one-dimensional physicalPatchedColumnMap built from that same v, a, α and b:

    ‖stripJetOperator δ Q 4 M ∘ physicalPatchedColumnMap v a α hα b‖
      ≤ exp(|δ|) · [η · ((1 + |α|) · ‖v‖)].

All the important hypotheses are declaration-local and explicit: hM, hN, the original kernel equation, the slope bound, nonnegativity of η and the completed commutator bound. No proof-only ambient hypothesis can silently disappear from this written telescope. The slope condition already implies δ ≥ 0; no extra positivity assumption is needed by the invoked gauge/directional APIs. Zero v is allowed, as appropriate for this algebraic estimate; the theorem makes no nonzero-column or phase-normalization claim.

This lemma **consumes** a completed commutator estimate. It does not derive that geometric estimate, identify M with a retained nonlinear derivative, or derive N's original translation kernel by itself. The intended native callers must supply those facts from their actual original data. In particular, the separate ordinary cutoff supplier26b is a source candidate with pending compilation and cannot be treated as already accepted merely because this algebraic lemma is sound.

## Complete algebraic check

Set d to the exact production physicalDirectionalSource v α hα. Set U and V to the actual nativeFibrePatch and nativeFibreMerge for the same shift and fibre map. Set A to the source directional operator, D₀ to the smoothly reweighted target operator, Dδ to the original weighted target operator, and H = D₀ ∘ U − V ∘ A.

### Original weighted kernel to the directional kernel

The pinned stripJetOperator_directional theorem has the exact orientation

    A ∘ stripDirectionalSource δ 0 α = stripDirectionalTarget δ 0 α ∘ originalSourceOperator.

Evaluating it on the original v and using its actual kernel equation gives A d = 0. The source's explicit ha : |α| ≤ δ − 0 is the same bound as hα; the change from physicalDirectionalSource to the production directional map is its exposed definition and proof irrelevance, not an equality between distinct states.

The pinned norm_stripDirectionalSource_le theorem gives

    ‖d‖ ≤ (1 + |α|) · ‖v‖.

It applies to the actual source completion and retains the full raw jet, including the longitudinal product-rule slot. This is not a claim that a weighted longitudinal translation is an isometry.

### Exact source and target gauge identities

Let G be stripWeightGauge δ 0 Q 4, let G₀ be stripWeightGauge 0 δ Q 4, let T be stripWeightTargetGauge δ 4 and let Tb be stripWeightTargetGauge (−δ) 4. The pinned production definitions make G₀ the inverse of G and Tb the inverse of T on the actual completed spaces.

The target coefficient's hM gives the exact completed gauge relation

    D₀ ∘ G = T ∘ Dδ.

Evaluation on G₀(U d), followed by G(G₀(U d)) = U d and Tb(T y) = y, gives

    Dδ(G₀(U d)) = Tb(D₀(U d)).

The source's equality chain has this orientation at every step: hTT is reversed first, hPoint is reversed under Tb, and hGG then replaces the double source gauge. There is no unproved cancellation of a variable frame or of a weight derivative.

Because A d = 0, the actual commutator satisfies H d = D₀(U d). Consequently,

    ‖D₀(U d)‖ = ‖H d‖
      ≤ ‖H‖ · ‖d‖
      ≤ η · ((1 + |α|) · ‖v‖).

The nonnegative factors used in these inequalities are the explicit hη and ordinary norm nonnegativity; the order of multiplication in the final real inequality is correct.

### Target norm and the one-dimensional column

The pinned norm_stripWeightTargetGauge_le, applied to −δ, gives ‖Tb‖ ≤ exp(|δ|). The exact gauge transfer therefore gives the claimed bound on Dδ(G₀(U d)).

The production physicalPatchedColumn is definitionally G₀(U d). The production physicalPatchedColumnMap is the real toSpanSingleton map for that exact completed state. Its norm_comp_physicalPatchedColumnMap theorem identifies the operator norm of composition with the norm of the derivative evaluated on that state, without an additional scalar, normalization or choice.

It is correct that the final equation-defect bound uses the target-gauge factor exp(|δ|), rather than multiplying by the full source-gauge norm exp(|δ|)(1+|δ|). The source gauge has already been handled through the exact operator conjugacy. This does not drop that gauge from the physical state: the actual G₀ remains in the definition and the transfer equality.

The shift a and the complete fibre map b remain inside the actual completed patch/merge commutator throughout. The bound introduces no hidden dependence on a and does not estimate a weighted translation by an unweighted norm. The general α statement includes both signed applications ±δ, but their native signed shifts and physical-column attachment are still caller responsibilities.

## Pinned API and elaboration inspection

The directly imported PhaseColumnOperator provides the exact norm-to-singleton readback. Its public chain through PhaseColumnResponse and PhaseColumn supplies the exposed physicalDirectionalSource and physicalPatchedColumn definitions. PhaseColumn publicly imports the actual directional and fibre-splice modules, preserving the argument order and trace-plane types.

StripSmoothWeightSplice provides the exact target conjugacy with the pure longitudinal identity and no completeness or finite-dimensional hypothesis. StripDirectionalGauge provides the original-to-directional kernel identity and the 1+|α| norm bound with the same P and exponent4. StripWeightOperatorTransport's target norm theorem occurs before its later CompleteSpace restriction; the generic theorem therefore does not omit a required completeness premise.

BlockF2WeightGauge is directly imported with import all in the candidate. Its exact equivOfInverse definitions justify the reductions used for G₀ = G.symm and Tb = T.symm. The existing production NativeTrinePhysicalPhaseSliceInversePhysicalColumnResidual uses the same hGauge/hPoint/hGG/hTT/hTransfer pattern with the same argument order; the candidate adds the actual original weighted-to-directional step and singleton norm readback to that algebra.

I found no concrete source or inspected API blocker. This remains an uncompiled source conclusion; an actual fresh run and exhaustive rendered-contract/origin audit are still required before production acceptance.

| Immutable production input at candidate2924 | Bytes | SHA256 | Git blob |
| --- | --- | --- | --- |
| JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseColumnOperator.lean | 7174 | cf8a6b15dac53d0c2c7ca9e4219e1dc96cd3d5b357da1885e3c8f5f1b2f6ea53 | d61b16e3882fb8b7ce9f9ceb215101658e4fbe27 |
| JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean | 8753 | 813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c | 4ee931071076c2054c4aed0f689faf581bc42d43 |
| JainFirst/Native/BlockF2WeightGauge.lean | 20703 | a79358d0a9bbb45e59c41417e550f826b61971c4242a09131fbb0ab5034e4df4 | 36730a2403d0408b5456501a45c979ae789fa3a3 |
| JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalColumnResidual.lean | 5700 | 24c3a8b8faaa7f7bf3ee0baef44abc2465aff98b868ecc9a097aeb745c3a3c60 | f6c248946c4c55e95727d2cb0c0b9617571bdeca |
| JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseColumnResponse.lean | 12696 | c828ce48360bc625f44f25662efda7c7da5a27d1bff7e71028fe64df4545bba6 | 60ea370cb65e0aa244b6137e1cb566e56d8806d5 |
| JainFirst/Native/StripAnalysis/StationaryDirectionalStrip.lean | 12463 | e73925c81df0fdc03553de8fe7f1808c012b13acb519d1e01b680e8dbad941b1 | 21f918b592059d338f748f92ae389ee39a25ce76 |
| JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseColumn.lean | 10279 | fa97eb2fdae47dc9c25e059dc6c022aff0570c7471909bdf209407777abf8fae | 1ae7de7e15ffd51e5b5194a2e1c5db1888ffb725 |
| JainFirst/Native/StripAnalysis/StripDirectionalGauge.lean | 17348 | 33f34cbd9f60741e18e7355dc24d18a6dc8ae298e9ac744f4c8e6d62496fe55e | c160b99b3aa89371478f240790f4bd87c4387d5e |
| JainFirst/Native/StripAnalysis/StripWeightOperatorTransport.lean | 7889 | 1b2240dc729b9f7ded4b0b5a47532fd623ada310f990b1bd9d8b4038f2ff315b | 46766545ebe0fdf9079fb878aeacaee121c6a3c7 |

## Scope and disposition

No source edit, compiler invocation, cache change, production promotion, manifest change or controller activation was performed in this review. The native complete binding inventory is /tmp/jain-6e96-physical-column-defect-independent-review/immutable-public-bindings.json.

This PASS is for the exact generic algebraic theorem and the inspected production interfaces. It does not establish a native original kernel, the desired completed commutator, a phase response, a column lower bound, a glued kernel, a right inverse, or the full sliced-inverse conclusion. Those remain separate actual-data obligations. The original continuation-maps--breaking-sliced-inverse action stays Open.
