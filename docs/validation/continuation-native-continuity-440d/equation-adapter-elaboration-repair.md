# EquationAdapter elaboration repair and failed hosted attempt

## Exact compiler diagnostic

Seeded validation run `48433059255`, attempt 1, job `148764521428`, completed with failure on 2026-12-10 at 00:28:49 UTC. The actual checkout was `9e637780683e2703976fe577693334f62679276a`, from validation head `78b21a389840ad4d3e9432e2c457326308dbb451`. The job log prints the complete 65-root plan; all 65 source hashes match the frozen input map.

The sole reported failing root was `JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter`. Lean reported:

```text
EquationAdapter.lean:86:61: (deterministic) timeout at whnf,
maximum number of heartbeats (2400000) has been reached
```

This occurred while elaborating the `SourceCoordinatesContinuous` hypothesis of `continuous_nativeMap_of_background`. The incremental build failed; the separate 65-root fresh gate did not start. Four owned roots (Core, Interfaces, Families, Paper) built during that incremental attempt. The upstream audit executed and printed 1,599 declarations, 365 required APIs and only the standard three axioms. These observations are incremental diagnostics, not final fresh-gate or owned-audit acceptance.

## Minimal source repair

The exact repaired Git blob is `ec10f07f583a5874d32a8243a639b2ecd7b958a1`, 4,759 UTF-8 bytes, SHA-256 `12f622161dd84e34ce6ad7cbd437c4b0f658cb4833535d55f048b4abd6fbaef4`.

The only source change is the explicit existing plane family in the hypothesis:

```lean
(hCoordinates : SourceCoordinatesContinuous (planes := fun q ↦ (W q).planes)
  parameter hδ state gauges)
```

Independent exact-byte review passed. `SourceCoordinatesContinuous` has the named implicit `planes` argument and no `T` argument. Supplying this family avoids asking elaboration to recover it through the dependent Sobolev state type. The supplied states and gauges, theorem conclusion, proof body, original parameter space, all original thresholds, and heartbeat/compiler settings are unchanged. No analytic or final-map-continuity assumption is added. Actual elaboration of this repair is still required.

All other seven owned Lean files remain byte-identical to `d66911d240fa17ae910f449fdb7a54b0c1396c82`. The primary source checkpoint for subsequent validation is the commit containing this repair.

## Failed attempt evidence and preserved cache

The failed run successfully saved the compatible incremental cache under:

```text
lean-v1-46bc52e7df9951794fac271d46a5013a-continuation-native-440d-full-48169698680-1-9e637780683e2703976fe577693334f62679276a-1
```

It published artifact `16351122644`, `lean-checkpoint-1`, 3,630,425,301 bytes, provider SHA-256 `3ce10c5b37080decb58e209720f53ca4c8abd4bbe7502850eb8b6074b0af6170`. The log reports inner gzip SHA-256 `e1531824d95fd8779952f8653fe268bda86534932620d3f1709f092ef7127e66`, 3,630,424,943 bytes and 101,988 inventoried files. The raw checkpoint has not been received or independently verified by this task.

The complete connector-decoded job log was retrieved: 1,788,538 UTF-8 bytes, SHA-256 `e12e2a0d1309e3b9a148f6340a08ac6155cc2e199ae04cd993631babea0f7b3c`, 3,782 split lines. Its large immutable-blob upload did not return before the cloud execution runtime was replaced. The upload outcome is being inspected by its content-derived Git object identity before any retry. This small source checkpoint deliberately does not depend on that outstanding large upload.

The final-only evidence consumer remains unchanged and was not run on this failed producer. Both validation PRs remain isolated and must not be merged. The original action remains Open with all three prerequisites and frozen layout unchanged; PR #134 remains an independently managed integration dependency.
