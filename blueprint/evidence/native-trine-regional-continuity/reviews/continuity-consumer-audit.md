# Independent source review: regional-trine physical continuity consumers and audit

Date: 6 December 2026.

Reviewer: `trine_class_design`.

Disposition: **PASS for mathematical contract and source proof design, with strict compilation and execution of the axiom audit still pending.** No compiler was started during this review. This report does not grant kernel acceptance or close the coherent-family construction action.

## Independence and exact scope

The reviewer did not author either consumer implementation or the audit reviewed here. The reviewer authored `NativeTrineRegionalContinuityTube.lean`, so this report does **not** constitute independent review of that implementation. The root's separate `continuity-tube.md` review covers that dependency. Its exact source hash is recorded below to bind the consumer interface.

Reviewed implementations and audit, relative to `/workspace/scratch/ecb52ac89d85/unit-vector-flows-lean`:

| Source | SHA-256 |
|---|---|
| `JainFirst/Pairwise/NativeTrineRegionalContinuity.lean` | `a6c0d9758d5aa53150efead75161c298b11b456b868cdabba6853d662e365880` |
| `JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean` | `af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4` |
| `JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean` | `4c34770baa4fdcca04d350672859e7d95df87d9a4750ead872f7afeff49e365a` |

The tube dependency is `NativeTrineRegionalContinuityTube.lean`, SHA-256 `0769838bf3550b46e83a6bbc410ed6ff938b066f4ca3d938993cc317ef3063b0`. The checkout HEAD while reviewing was `7660e3b31cee04c668e2c07e58f6f3dd16ac57f6`; the new files were reviewed by content hashes, independently of their staging state.

## 1. Exact mathematical statement

The local consumer assumes the original inverse-family geometry `I`, the original spliced-source data `S`, the same nonnegative weight, an actual base packet `T₀`, a continuous parameter map into one original gauge neighborhood, and a supplied family of original `TrineRegionalZeroData` packets. Its analytic premise is continuity of the supplied corrections after application of the inverse of the SAME `S.sourceEquiv`.

It concludes continuity of their compactified coordinate maps and physical maps in the existing continuous-map spaces. The physical target is exactly

`C(ChordInterval × ChordInterval, TrineProduct)`.

No correction is chosen in these theorems. Neither the restored offset, its almost-everywhere physical readback, the equation-zero proof, the correction, the source planes, the tube, nor the original radius is replaced. The geometric argument does not need the equation-zero field; retaining the full original zero packet makes it apply to every supplied family satisfying the stated fixed-source continuity premise.

The positive-weight native-map theorem uses the literal existing recovery, whose map field is definitionally the same physical map. The arbitrary supplied-recovery theorem requires equality of the complete compactified maps and transfers continuity along that equality. Its weaker nonnegative-weight premise is appropriate because it is not constructing the supplied native recovery.

## 2. Almost-everywhere equality and the entire compactification

The three private helpers in `NativeTrineRegionalContinuity.lean` were read in full.

1. `regional_compactValues_eq_fullBoundedValue_finite` specializes the actual `compactValues_pullback` to `(s,t)` with `t : ChordInterval`. It discharges the clipping identity using `t.property`. The regional membership premise is present, so the off-region zero fallback in the underlying compactification is not used.
2. `regional_fullBoundedValue_eqOn_closedStrip` uses `Measure.eqOn_open_of_ae_eq` on the original measure `volume.restrict openStrip`. Both representatives are bounded continuous functions. It then uses continuity on the closed strip, `openStrip ⊆ closedStrip`, and `closedStrip ⊆ closure openStrip`. Thus equality on the two finite boundary lines is derived rather than inferred directly from an almost-everywhere statement.
3. `regional_dist_compactValues_le_dist_readers` compares two original tubes with potentially different moving source planes. On all finite evaluations it obtains the bounded-reader norm estimate. The set where the same distance inequality holds is closed in the full square. The image of `Prod.map stripParameter id` is dense in that square, so the estimate extends to both infinite ends as well. `ContinuousMap.dist_le` then proves the uniform metric bound on the entire compactification.

The third step is essential: the result is not limited to a finite strip window, to interior points, or to pointwise convergence. No continuous dependence of the pointwise tube choices is supplied. The actual compactified maps already have continuous representatives; density transfers a norm bound between those same representatives.

The public coordinate theorem applies `continuous_valueReader` to the supplied fixed-source states and uses `valueReader_ae` with the exact moving tube. `sourceEquiv.apply_symm_apply` recovers the original correction. The uniform distance comparison and `squeeze_zero` then prove continuity for an arbitrary topological parameter space, with no first-countability or metric assumption on that space.

An initial documentation phrase saying “uniformly continuous” was corrected by the author before the frozen hashes above. The theorem proves continuity **in the uniform norm**, not `UniformContinuous` as a function of an arbitrary parameter space. The frozen documentation now matches the theorem.

## 3. Physical readout and native recovery

`continuous_regionalZero_physicalMap` first obtains continuity of the actual compactified coordinates. Continuous evaluation makes these coordinates jointly continuous in parameter and compactified point.

It then applies the tube theorem to precisely `(C b).tube_data`. The displacement lies in `ball 0 I.radius` because the actual tube's `compactValues_ball` theorem and its `radius_eq` identify this with the retained original radius. No smaller ball is substituted.

The final equality uses `tube_data.compact_literal` to identify the literal splice with the supplied zero's own physical tube. Applying the continuous-map uncurrying theorem therefore yields continuity in the existing compact-open topology on the full square.

The native-map adapter is literal: `TrineRegionalZeroData.nativeStrip` stores `C.physicalMap` as its map field. Smoothness, the full original physical equation, both brane boundaries, full exterior chord paths and finite original energy remain the already established properties of that same recovery. This module does not claim a new regularity or energy theorem.

## 4. Restriction to a later ray preserves the supplied family

`NativeTrineRegionalContinuityFamily.lean` introduces only four transparent definitions:

- `regionalRayInclusion`: the same real neck, viewed in the original ray;
- `regionalSourceNeighborhood`: the inverse image of the original gauge neighborhood;
- `regionalSourceParameter`: the same original gauge parameter on this inverse image;
- `regionalSourceCoordinates`: the original correction read by the inverse of that exact original source equivalence.

Each gauge neighborhood is open in the later ray and contains its base point. The proof of `continuous_regionalZero_physicalMap_on_ray` takes its base value-reader packet to be **`(C a).tube_data`**. It does not introduce an unrelated packet at the base neck. It applies the local theorem on this original neighborhood and then uses `continuousOn_iff_continuous_domRestrict` and the neighborhood property to obtain continuity at the base point.

Thus `N` only restricts the allowed parameters. The family `C`, each correction, its equation and offset, and the original source data remain fixed. The native-map and arbitrary-recovery corollaries preserve these same objects.

The final two corollaries were separately reviewed after their addition. `continuous_regionalZero_recovery_on_ray` promotes continuity of the complete compactified map to continuity of the same supplied native strip `g` using the original `stripTopology`, which is definitionally induced by `u ↦ u.map`. `continuous_regionalZero_quotient_on_ray` uses the supplied nonstationarity proofs to map continuously into the original nonstationary subtype, then composes with the genuine native `stripPoint` quotient projection. `isQuotientMap_stripPoint` provides its continuity for the original translation relation. There is no new quotient, section, phase slice, representative selection, or assumption of quotient injectivity. The only additional premise of the quotient corollary is the necessary nonstationarity of the same supplied `g`.

No finite-carrier theorem is needed for this per-member implication: it is universal in the original matching pair. Attaching it to every member of an already selected complete carrier does not itself require another selector. Constructing that coherent carrier family and discharging the fixed-source continuity premise remain separate obligations.

## 5. Lean API and elaboration review

The supporting mathlib checkout was verified to have HEAD `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, exactly the revision in this repository's `lake-manifest.json`. The toolchain file is `leanprover/lean4:v4.36.0`.

The actual source signatures were checked for:

- `Measure.eqOn_open_of_ae_eq`;
- `Set.EqOn.of_subset_closure` and the order of its subset hypotheses;
- `Continuous.clm_apply`;
- `tendsto_iff_dist_tendsto_zero` and `squeeze_zero`;
- `Continuous.congr` versus `ContinuousOn.congr` (their equality directions differ);
- `continuousOn_iff_continuous_domRestrict`.

The uses agree with those signatures. The original source-equivalence definition is exactly the gauge equivalence expected by `valueReader_ae`. The inverse/apply cancellation retains the same moving source, rather than silently coercing to an unrelated plane family. Native map reduction is supported by the exposed existing recovery definition and its explicit `nativeStrip_map` theorem.

No concrete remaining Lean type or elaboration defect was identified in the two consumer sources. This source review cannot substitute for compiling the exact sources and their audit.

## 6. Exhaustive audit review

The audit directly public-imports and import-all-imports all three implementation owners. It enumerates constants by `getModuleIdxFor?` and the exact owner module, using the non-exporting environment. This covers actual originating private and generated declarations rather than a hand-selected namespace prefix.

It checks each required public declaration against both the full and exported environments, rejects private names, verifies its actual owner, and checks its kernel declaration kind. It rejects duplicate owners and required heads. A separate read-only source scan confirmed an exact match between the source-declared public APIs and the audit table:

| Owner | Required public heads | Theorems | Definitions |
|---|---:|---:|---:|
| `NativeTrineRegionalContinuityTube` | 1 | 1 | 0 |
| `NativeTrineRegionalContinuity` | 3 | 3 | 0 |
| `NativeTrineRegionalContinuityFamily` | 13 | 9 | 4 |
| Total | 17 | 13 | 4 |

There were no missing, extra or duplicate source-declared public heads in this comparison. The table covers the tube's public interface; this is not an independent mathematical review of its authored implementation.

For every originating declaration the audit calls `collectAxioms` and rejects anything outside `propext`, `Classical.choice`, and `Quot.sound`. The actual Lean 4.36.0 implementation of `collectAxioms` was inspected: it internally switches to `env.setExporting false` and recursively collects dependencies, using the imported precomputed transitive information where available. Hence this use is not weakened by the current exporting setting.

The emitted schemas are `NATIVE_TRINE_CONTINUITY_AXIOMS` and `NATIVE_TRINE_CONTINUITY_ORIGIN`, with names, module, kernel kind, privacy, required-kind status and recursive axioms, plus per-origin counts. No runtime declaration count or successful axiom result is asserted here before execution.

## 7. Paper correspondence and remaining boundary

The manuscript explicitly gives strip maps the compact-open topology on the compactified strip square. The reviewed theorems use that complete compactified continuous-map space and its uniform metric; their topology is consistent with the paper. No manuscript edit is indicated.

The full action `gluing-smoothness--trine-coherent-native-continuity` remains supporting-only until the produced coherent family is attached with its exact fixed-source continuity theorem. These modules neither construct that family nor prove neck injectivity, quotient fullness, an index formula, or a collar. Their statements and documentation respect that boundary.

## Supporting source fingerprints

| Source | SHA-256 |
|---|---|
| `NativeTrineRestoredEquationReadout.lean` | `81aca139eb4e2f96091b5cee47308fca954ed223fb3c759e4830d56a3239b83c` |
| `NativeTrineRegionalZeroData.lean` | `6ba4458332a5d96970d1ceb6b0ba7545915a4bac7ce65e5bc9845bcf6454dd7e` |
| `NativeTrineRegionalZeroRecovery.lean` | `0bf8a7fb2fb4d30d59863573c6388c46c6bf4fc85ae840d5eaf7b4ffad5ab23c` |
| `TrineHeightGluingSplicedSource.lean` | `05208653a9ee94512f9184fd2e1e39f1327a175c34d5a54f617babbeac45fa17` |
| `SpatialStripTube.lean` | `4d3d9dc8686dd10add936f375756df464f1676b1bb9415f614706462e57e8828` |
| `BlockC2Geometry.lean` | `cb5ef5ce0e7bae47dc5c075b4c3addda04afe6a6f1c5127cf37e8bf49eb4defc` |
| `SliceStationaryStrips.lean` | `273d65efb235a6ad33c86287753c529c4e0984f9f29ef75a322a3679300de0e3` |
| `StripTopologyCore.lean` | `29699522fdd20dc2f81c18773378a64f105c20d1a413868cb999fe3e08fcd9c3` |
| `StripShiftQuotientTopology.lean` | `6154b058a6529e9311f489de480676ffa4f703af59284f7c433839ef944145f9` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453` |

