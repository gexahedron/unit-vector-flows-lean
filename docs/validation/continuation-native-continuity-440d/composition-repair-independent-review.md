# Independent source review: expand the retained local composition

Status: PASS for the minimal source repair only. This review does not claim compilation or fresh-gate acceptance.

The original ninth producer log is Git blob `c68f5a47d1a6138b896d11825f3f4cc06b1fbb47`, 207,246 UTF-8 bytes, SHA-256 `a02a638850cfd9a942c4a0172964baba83ca0f43cb69676cd4a906127a6bd3ec`. Its owned CoherentAdapter diagnostic at line 95 displays a continuous composed function `(fun p => ...) ∘ fun q => ...`, where the expected target is the corresponding direct function of `q`. The failure remains in incremental compilation; no fresh success follows from this log.

## Exact candidate

| Role | Git blob | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| Baseline | `e6dd19e5776002679ee74f99c03f7a091799276a` | 11,876 | `fbbbb49153d6c781b12764b501f07d2b46bb4e5d6bf38de8873361fc017ab968` |
| Root-authored candidate | `10bbef4402130f792475cb6dfcd572984fad136f` | 11,895 | `5bf0f8c573ab5b35e267bdf0ef19f7d752ff2127099899c240bcf24b975edfe1` |

I fetched the candidate independently, recomputed its UTF-8 size/SHA-256, and verified exact whole-file equality to the baseline after the single unique insertion of the 19 ASCII bytes `Function.comp_def, `:

```lean
    simpa only [Function.comp_def, carriedState, lift, j,
      PhysicalPhaseGaugeNeighborhood.originalInclusion,
      nativeGaugeParameterInclusion, neckRayInclusion] using hContinuous.comp hLift
```

Every other byte is unchanged. All three public theorem statement texts, imports, options, local gauges, states, physical phases, thresholds, regions and audit heads are identical to the baseline.

## Definitional fit of the actual diagnostic

The existing composition `hContinuous.comp hLift` evaluates the supplied source-continuous function on the exact `lift q`. The added standard composition rule rewrites `f ∘ lift` as `fun q => f (lift q)`. The already listed definitions then reduce the original inclusion and `j` to the original parameter at `q.val.val`.

In particular, the state argument reconstructed as a subtype pair with value `q.val.val.val` is the original `q.val.val : Ici N`; its proof field differs only propositionally, so structure eta and proof irrelevance identify the terms definitionally. The gauge argument similarly has the same parameter value and proof of membership in the same supplied gauge neighborhood. No source-equivalence unfolding, different state, new coordinate choice, shrinkage of the open set, or later threshold is involved.

This is the direct normalization missing from the printed residual composition. The rule is used only in the existing proof of `continuousAt_carriedState_of_phaseNeighbourhood`; it introduces no public declaration, assumption or mathematical change. The source scope remains nine owned roots and the existing 110-root plan. Actual Lean elaboration and the complete fresh audit remain to be observed.
