# Independent CoherentAdapter elaboration repair review

Decision: PASS for the exact source delta and preserved contract. Lean compilation, fresh checks and runtime audit remain pending.

Path: JainFirst/Unconditional/ContinuationNativeContinuity/CoherentAdapter.lean.
Baseline Git blob: 05a7946d4aedbc51f29261d2ef880f93a78e83e0.
Baseline SHA-256: 60dff0aaf6fbee2b40bf5bd952d7ecb1f544d6105793b4a85cb0ae3ae034517f.
Candidate Git blob: e6dd19e5776002679ee74f99c03f7a091799276a.
Candidate: 11876 UTF-8 bytes; SHA-256 fbbbb49153d6c781b12764b501f07d2b46bb4e5d6bf38de8873361fc017ab968.

I independently fetched both complete blobs and reproduced the candidate by exactly four single-occurrence replacements inside the first and third proofs. All other bytes are identical. I separately compared the full statements of continuousAt_carriedState_of_phaseNeighbourhood, correctionAt_mem_original_region, and continuous_nativeMap_of_coherentCorrections: all three are byte-identical. The second theorem, including its complete proof, is unchanged.

## Four proof changes

1. The local map j names the implicit physicalPhaseGauge base explicitly as neckRayInclusion hPhaseNeck a. This is already the base of V in the unchanged public statement. The gauge G, map value, membership proof and ray inclusions remain the same.

2. The first open-embedding continuousAt_iff application explicitly gives the existing carriedState map as g and the existing base element of U as x. It uses the same hAt proof and the same open neighbourhood.

3. A local hCancel states that the original sourceEquiv applied to x q equals state q.val. Its proof is that exact ContinuousLinearEquiv's apply_symm_apply theorem. Because x is carriedState, its input is definitionally the inverse application of that same equivalence to that same state. hRegion then rewrites hCancel q and uses the unchanged hRegional q.val. No inverse, correction, gauge or regional witness is replaced.

4. The composed local readout continuity proof explicitly changes h to the definitionally expanded map evaluating the original tube map at sourceEquiv (x q). The only simplification then uses hCancel. The final open-embedding application explicitly gives the same literal native map on Ici N and the same base point of D. Its direction is unchanged.

## Independently checked source contracts

At validation head 80324213d30a46a4715e3713d9fb47192de17345:
- Interfaces.lean, blob 47cc6420dd0d90976a74d5c5539508cb0372ac9e, exposes carriedState as the inverse sourceEquiv application and regionalReadout as evaluation of the tube map after the forward sourceEquiv. These definitions justify the local cancellation and the explicit change.
- JainFirst/Pairwise/TrineSpatialGluingProjectionGaugeSource.lean, blob d2fbc7f0dceef920dc66aff62f143a609f38384e, defines exposed WeightedSourceGauge.sourceEquiv with result StripW1p ... ≃L[ℝ] StripW1p .... It is a ContinuousLinearEquiv, so no substitution of an unrelated LinearEquiv is needed.
- The locked lake-manifest.json, blob 91cb985e775b02a98ea5f72c4c696893702c6e03, pins Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Its Mathlib/Topology/Maps/Basic.lean, blob 571a6ece5e4d5a576e73d3f17276248a8a646ec1, gives IsOpenEmbedding.continuousAt_iff with outer map g and source base x, relating continuity of g composed with the embedding to continuity of g at the image point. Both newly explicit applications match this signature and the existing goals.

The finite correction family S, restricted family S.later hN, existing common final neck N, original physical phase, supplied gauge, original equation certificate, and literal native recovery remain unchanged. The relative-open neighbourhood argument still proves continuity at the same base of the original closed ray, including its first neck; it does not restrict to a later ray or introduce a continuity premise.

No imports, options, resource limits, linter settings, public APIs, audit inventory, hypotheses, constants or conclusions are changed. This review reports source equivalence and the intended elaboration repair only, not successful execution.
