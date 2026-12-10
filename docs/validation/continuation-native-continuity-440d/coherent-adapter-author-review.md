# CoherentAdapter: proof-body repair after the eighth validation build

Status: authored source review of a compilation candidate. This is not an independent approval or a Lean pass. No ref, workflow, branch, manifest, audit, blueprint record, or peer source was changed by this preparation.

## Immutable inputs and candidate

| Role | Git blob or source commit | UTF-8 bytes | SHA-256 |
| --- | --- | ---: | --- |
| Baseline CoherentAdapter.lean | `05a7946d4aedbc51f29261d2ef880f93a78e83e0` | 11,321 | `60dff0aaf6fbee2b40bf5bd952d7ecb1f544d6105793b4a85cb0ae3ae034517f` |
| Candidate CoherentAdapter.lean | `e6dd19e5776002679ee74f99c03f7a091799276a` | 11,876 | `fbbbb49153d6c781b12764b501f07d2b46bb4e5d6bf38de8873361fc017ab968` |
| Complete original eighth job log | `b0b9f08ddbc4e926f327d5d58840319a807600d9` | 218,323 | `c73cfca3892f9fc52b7f725006a1e2728cdac8cf8399c4379b81e25a20e862ef` |

The baseline path is `JainFirst/Unconditional/ContinuationNativeContinuity/CoherentAdapter.lean`, owned source commit `0400500d6c9b0731db78712380c1364359d945ad`. The failed validation head is `80324213d30a46a4715e3713d9fb47192de17345`, prospective integration `0bc673be8fd55db2a785378c2b56da6a071ad8cb`. The actual log shows all eleven coherent dependency modules compiled and the owned adapter failed during incremental compilation; the fresh gate was not invoked.

## Diagnostic-aligned changes

1. At original lines 80–81, bind the existing physical-phase base explicitly as `(a := neckRayInclusion hPhaseNeck a)`. This is already the base in the supplied `V` type. It fixes the gauge's dependent base before the neighborhood type and `q.property` are elaborated. The parameter map, gauge, and neighborhood are unchanged.

2. At original lines 206 and 219, add one local equality `hCancel (q : D)` stating that the exact original source equivalence applied to `x q` is `state q.val`. Its proof is a direct application of that equivalence's `apply_symm_apply`. By the existing definitions of the local `x` and exposed `carriedState`, `x q` is precisely the inverse application of this same equivalence. Regional membership now uses `rw [hCancel q]` followed by the existing `hRegional`. For continuity, an explicit `change` writes the existing composed readout as the exact displayed native tube map at `e (x q)`, and `simpa only [hCancel]` identifies it with the original tube map at the same state.

3. At original line 221, explicitly bind the open-embedding theorem's outer function `g` to the literal restored map on `Ici N` and its source point `x` to the original gauge-domain base. The same explicit binding is applied at original line 102 to the analogous first-theorem transfer from the open local domain `U`. That first occurrence was not separately reported as an error in this log; the change addresses the identical inference mechanism without changing its argument.

There are four exact, unique text-replacement blocks below; the final block contains both the readout spelling and final open-embedding application. Every edit lies inside an existing proof body.

## Exact APIs checked

`WeightedSourceGauge.sourceEquiv` is a `ContinuousLinearEquiv`, not merely a `LinearEquiv`. Its exposed definition is in `JainFirst/Pairwise/TrineSpatialGluingProjectionGaugeSource.lean`, Git blob `d2fbc7f0dceef920dc66aff62f143a609f38384e` at the eighth validation head. The source body SHA-256 is `7f698ae85aeb78416aa2859455988582d7e12f35711765c4272c2a2994b28318`.

At locked mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Topology/Algebra/Module/Equiv/Basic.lean` defines:

```lean
@[simp]
theorem apply_symm_apply (e : M₁ ≃SL[σ₁₂] M₂) (c : M₂) : e (e.symm c) = c :=
  e.1.right_inv c
```

The inspected file SHA-256 is `5ea242bbdfe0b5947303815c18e18cd4f1e0eae0e4b0f8192c8e241c0613172b`. The explicit local equality applies this theorem directly; it does not rely on a new transparency option or a different equivalence.

At the same lock, `Mathlib/Topology/Maps/Basic.lean` (SHA-256 `fcdd5e46ad9924bb5856d930564810ec9a42271685aed556c89a571997cd44ca`) has:

```lean
theorem IsOpenEmbedding.continuousAt_iff [TopologicalSpace Z]
    (hf : IsOpenEmbedding f) {x : X} :
    ContinuousAt (g ∘ f) x ↔ ContinuousAt g (f x)
```

The named outer-map argument is `g`; `f` is the subtype inclusion furnished by `isOpenEmbedding_subtypeVal`. Both repaired applications use this exact API. The earlier compiled Interfaces source `47cc6420dd0d90976a74d5c5539508cb0372ac9e` exposes `carriedState` and demonstrates the same source-equivalence cancellation after explicitly fixing its expression.

## Contract and scope checks

The following public declaration texts, starting at `theorem` and ending at `:= by`, were compared byte for byte against the baseline and are unchanged:

| Public theorem | Header bytes | SHA-256 of unchanged header |
| --- | ---: | --- |
| `continuousAt_carriedState_of_phaseNeighbourhood` | 830 | `91681cdbfa25b0d918851fe7efa30b7ef26c41a87a25148c35c4e78a084d645e` |
| `correctionAt_mem_original_region` | 259 | `b66977bed99df4cdb830a010b8fc8bca3083635f2d82603116eb31982ad2539a` |
| `continuous_nativeMap_of_coherentCorrections` | 1804 | `67e9462c1bd7545328f0770661648d0b71e0a6420a6371598522bde8fd7dca2e` |

The entire `correctionAt_mem_original_region` declaration and proof are also byte-identical. There are no new public declarations. Imports, section variables, options, universes, original assumptions, correction family `S`, local certificate `C`, common threshold `N`, weight, all gauges, all original regions, and literal native tube-map expressions in the conclusions are unchanged.

The proof still consumes the supplied certificate pointwise. It neither selects another global gauge family nor replaces any state. The original regional membership comes from the same `S.later hN`, and background continuity remains the same `hOriginal.1`. The target remains the whole closed ray `Ici N`, including its endpoint, for every supplied family member. No native-map continuity premise, smaller region, later threshold, or additional analytic assumption is introduced.

The current public inventory remains three theorems in this file, nine owned roots, and the unchanged 110-root validation scope. The owned audit inventory needs no change. The original action remains unpromoted pending actual fresh validation and evidence review.

## Executed source checks

- Recomputed baseline, candidate, full-log, and inspected API file SHA-256 values from their exact UTF-8 byte strings.
- Applied exactly four unique replacement blocks; reversing those blocks reproduced the baseline byte for byte.
- Compared all three public theorem headers byte for byte and checked the full middle theorem is unchanged.
- Created only the immutable candidate blob and fetched it back byte-identically.
- No Lean invocation or compiler success is claimed by this source review. The candidate was sent to `ci_monitor` for independent review before publication.

## Complete replacement blocks

### Block 1

Before:

```lean
      (physicalPhaseGauge F G).neighborhood :=
```

After:

```lean
      (physicalPhaseGauge F (a := neckRayInclusion hPhaseNeck a) G).neighborhood :=
```

### Block 2

Before:

```lean
  exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hAt
```

After:

```lean
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff
    (g := carriedState (neckRayInclusion (F.start_le.trans hPhaseNeck)) G hδ state)
    (x := (⟨⟨a, G.base_mem⟩, hBase⟩ : U))).mp hAt
```

### Block 3

Before:

```lean
  have hRegion (q : D) :
      ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q) ∈
        (W (parameter q.val)).tube.region := by
    simpa only [x, carriedState, ContinuousLinearEquiv.apply_symm_apply]
      using hRegional q.val
```

After:

```lean
  have hCancel (q : D) :
      ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q) =
        state q.val :=
    ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4).apply_symm_apply
      (state q.val)
  have hRegion (q : D) :
      ((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q) ∈
        (W (parameter q.val)).tube.region := by
    rw [hCancel q]
    exact hRegional q.val
```

### Block 4

Before:

```lean
    simpa only [Function.comp_def, lift, regionalReadout, x, carriedState,
      ContinuousLinearEquiv.apply_symm_apply] using h
  exact (G.isOpen_neighborhood.preimage hParameter).isOpenEmbedding_subtypeVal.continuousAt_iff.mp hLocal
```

After:

```lean
    change ContinuousAt
      (fun q : D ↦ (W (parameter q.val)).tube.map
        (((G.gauge ⟨parameter q.val, q.property⟩).sourceEquiv δ hδ 4) (x q)))
      ⟨a, G.base_mem⟩ at h
    simpa only [hCancel] using h
  exact ((G.isOpen_neighborhood.preimage hParameter).isOpenEmbedding_subtypeVal.continuousAt_iff
    (g := fun R : Ici N ↦ (W (parameter R)).tube.map (state R))
    (x := (⟨a, G.base_mem⟩ : D))).mp hLocal
```
