# Same-family handoff: coherent trine corrections, compact escape and full-square continuity

Date: 6 December 2026. Prepared by `trine_class_design` from read-only source review.

## Scope and acceptance boundary

This note explains how the forthcoming coherent local-S family can consume the regional compact-escape and continuity APIs while retaining the same selected datum, full finite carrier, zeros, offsets, positive weight, rate, source gauges and quotient representatives. It introduces no proposed Lean type for Claude's unfinished producer. In this note **C** denotes that forthcoming once-selected family in mathematical prose; it is not the name of a declaration known to exist.

No source under `JainFirst/Unconditional/TrineCoherentCorrections/` was available in the checkout used for this review. A field projection from its eventual actual record, and any exact continuity-form adapter, must therefore be written and checked after that record lands. No producer or inverse source was edited, and no new action was claimed.

The older regional API has its own acceptance record. This extends the [existing regional producer handoff](https://github.com/gexahedron/unit-vector-flows-lean/blob/main/blueprint/evidence/native-trine-regional-coherent-handoff.md), fetched with Git blob SHA `4c1ca8a5f854a8f20ed0afcf1a23514121875750`. The new escape and continuity sources below have source review; their strict compiler and exhaustive audit acceptance was still pending when this handoff was drafted. Use the root's final exact-source receipts for acceptance, rather than treating this note as a compiler result.

All new API names below are in `JainFirst.Pairwise.TrineAmbient`; the original packet proposition is in `JainFirst.Pairwise.NativeBaseStage`.

## 1. Retain the original complete carrier and geometric choices

The carrier is exactly

```lean
TrineHeightBrokenConfigurations D
```

It is the dependent sum of the full original input chord, full original output chord, matching intermediate chord, and the two original isolated strip orbits. The left component is the output-adjacent strip; the right component is input-adjacent. No energy cutoff or selected subcarrier is used.

For every original member `b`, retain C's existing:

- `left` and `right` isolated gluing data;
- `splice : TrineHeightIsolatedPairSplice left right`;
- geometric `inverse : TrineHeightGluingInverseFamily left right splice.chart splice.planes`;
- source data `S_b : TrineHeightGluingSplicedSourceData inverse` and their actual selected gauges.

The `inverse` object names the retained alignments, middle and whole coefficient data, radius, neighborhood, chart radius and moving planes. Its presence does not impose a new comparison of the sliced inverse bound `M` with `inverse.inverse_bound`. Copy the same object; do not reconstruct it to change its numerical bound or its geometry.

The regional branch interface is exactly the first four fields above:

```lean
TrineRegionalBranchData δ b
```

It does not store the source gauges, original cap proof, rate, physical phases, slice range, uniqueness or coherent continuity. Keep those witnesses on C itself. The regional family should be a forgetful view of C, not a replacement for it.

## 2. A `2*M*K*exp(-rate*ℓ)` estimate is only one part of a regional zero

At a neck `ℓ`, the target type is

```lean
TrineRegionalZeroData L R ψ B I ℓ
```

Its six fields must come from the same already selected zero:

| Regional field | Required original data |
|---|---|
| `tube_data` | The exact original `TrineGluingNonlinearTubeData` packet `Z` at `ℓ`, for this same `I` |
| `offset` | The original completed target element `e : StripLp ... 4` |
| `offset_eq` | Its a.e. equality to `exp (δ * abs s) • F (background ℓ z, 0)` in the original strip measure |
| `correction` | The original state `x : StripW1p δ (originalMovingPlanes ℓ) 4` |
| `correction_region` | Membership of that exact `x` in `Z.tube.region` |
| `equation_zero` | The original `Z.tube.spatialOffsetSection ... e x = 0` |

The physical map is definitionally `Z.tube.map x`. The numerical exponential estimate does not by itself provide the packet, offset, regional membership or restored-equation identity. C must already supply those facts, or the producer must prove the precise attachment before filling the regional fields.

If the producer stores its zero in a phase-slice subtype, the regional correction is its underlying element in the **same moving full source**. A subtype with the inherited norm causes no norm change. If the producer instead stores a zero in a fixed source chart, the correction is its actual image under the same retained `sourceEquiv`; its equation and regional membership must be transported by the producer's literal restored-equation readback.

**Norm distinction.** Escape uses `‖regional.correction‖` in the original moving `StripW1p δ` norm. A bound on a fixed-source coordinate or on a Newton target parameter is not automatically this bound. The source equivalences are continuous linear equivalences, not asserted isometries. If the forthcoming producer's bound is in different coordinates, a proved norm comparison is necessary. A common vanishing envelope obtained from that comparison is sufficient for escape, but one must not simply relabel the other norm as the original norm. The producer's recorded contract promises the original moving-source estimate; if delivered in that form, this is a direct projection.

The offset is generally nonzero and is copied literally. If a target representative must be identified with the canonical parameter offset, the existing

```lean
TrineHeightGluingInverseFamily.parameterOffset_eq_of_ae
```

proves equality of target elements from their common physical a.e. readback. It does not justify replacing the offset by zero.

The existing `TrineHeightGluingCorrectionData.toRegionalZero` applies only when the producer actually returns that older type. That type requires `‖right_inverse‖ ≤ I.inverse_bound` and corresponding old-constant correction estimates. A sliced inverse with bound `M` need not satisfy those clauses, so C should not be forced into the older type merely to obtain a regional zero.

During C's construction, `I.exists_regionalZero_newton_radius hδ M hM` is available for any `M ≥ 0`: it returns the same packet and offset, a regional zero in the supplied inverse range, the estimate `‖x‖ ≤ 2*M*‖e‖`, and uniqueness in the stated ball and range. Once C is selected, the attachment should copy its zero; it should not run that pointwise producer again and choose another zero.

## 3. Package one regional family without losing C's stronger witnesses

The exact family input is

```lean
TrineRegionalFamilyData D δ
```

It has fields `branches`, `neck`, `bound`, `bound_tendsto_zero`, `zeros`, and `norm_le`. Copy C's original full-carrier branches and its common valid starting neck `N_C`. Fill `zeros b ℓ hℓ` by the six-field projection above from C's actual chosen zero at that same member and neck.

For C's promised common original constants, set

```lean
bound := fun ℓ : ℝ ↦ (2 * M * K) * Real.exp (-(rate * ℓ))
```

and use the existing theorem

```lean
trineRegional_exponential_bound_tendsto_zero (2 * M * K) hRate
```

with the **original** `hRate : 0 < rate`. The `norm_le` field is C's original moving-source estimate. The limit theorem requires no comparison with the old inverse bound. The family interface stores the envelope function rather than fields named `M`, `K`, or `rate`, so retain the original constants and the definitional envelope equality on C's side of the attachment.

This assembly is schematic until the producer record exists. It requires actual source names for its common threshold, exact branch data, exact zeros, offset and equation readbacks, original-source norm estimate, and original source gauges. There is currently no new theorem that projects these from an assumed `CoherentC` type.

Neither `A : TrineRegionalFamilyData D δ` nor its native recovery is a proof of coherence. The stronger phase, uniqueness, inverse-range and continuity witnesses remain with the original C.

## 4. Exact continuity predicate required by the ray consumer

Fix one original branch and its retained source data `S`. Let `N` be a retained later threshold with

```lean
hN : S.neck ≤ N
```

and let `Zfamily` be the restriction of the same regional zeros:

```lean
Zfamily : ∀ a : Ici N, TrineRegionalZeroData L R ψ B I (a : ℝ)
```

The precise existing consumer is:

```lean
S.continuous_regionalZero_physicalMap_on_ray
  hδ hN Zfamily hCoordinates
```

where `hδ : 0 ≤ δ` and

```lean
hCoordinates :
  ∀ a : Ici N,
    Continuous (S.regionalSourceCoordinates hδ hN Zfamily a)
```

There is no unspecified “continuous family” field hidden here. Expanding the predicate:

1. `regionalRayInclusion hN` sends a later neck to the same real neck in `Ici S.neck`.
2. `regionalSourceNeighborhood hN a` is the inverse image of the **original** neighborhood `(S.gauges (S.regionalRayInclusion hN a)).neighborhood` in the later ray.
3. On that entire neighborhood, the function required to be continuous is

```lean
fun b ↦
  (S.sourceEquiv hδ
    (S.regionalRayInclusion hN a)
    (S.regionalSourceParameter hN a b)).symm
      (Zfamily b.val).correction
```

Its codomain is the original fixed source at neck `a`, `StripW1p δ (Planes (a : ℝ)) 4`. The physical-map consumer takes its base value reader from `(Zfamily a).tube_data`; it selects no auxiliary tube or zero at that base neck.

### If C exports continuity in a different form

The preceding predicate must be proved from the producer's actual theorem, not assumed because its documentation says “coherent.” In particular:

- If C gives the exact same-gauge predicate, the adapter is unfolding and restriction.
- If C gives continuous ambient raw coordinates, `ContinuousWeightedSourceGaugeFamily.sourceEquiv_inverseAmbient` identifies the inverse raw reader with the same fixed-source map. The original source has the subtype topology; an exact raw-reader-to-source continuity lemma can discharge the predicate. The literal reader identity must be used.
- If C proves continuity only on a smaller open neighborhood of each base point, the full-neighborhood premise is not directly a projection. The new additive `NativeTrineRegionalContinuityLocal.lean` supplies exactly this weaker local-to-ray consumer, described below. It internally applies the arbitrary-parameter physical theorem on the actual smaller neighborhood and then assembles continuity at each base point.
- A bare `ContinuousAt` claim at the center is not a theorem that the whole fixed-gauge neighborhood restriction is `Continuous`. One must provide the appropriate same-chart pointwise argument or compatibility/local-to-global proof.
- Continuity in independently selected source gauges requires a proved comparison to the retained `S` gauges. Calling `exists_splicedSourceData` again does not supply equality of those choices.

None of these format adapters requires a new physical tube continuity proof. The full compactified physical readout is supplied by the reviewed continuity implementation.

### Available weaker local-neighborhood consumer

Use the exact new theorem

```lean
S.continuous_regionalZero_physicalMap_on_ray_of_local_coordinates
  hδ hN Zfamily hLocalCoordinates
```

with

```lean
hLocalCoordinates :
  ∀ a : Ici N, ∃ U : Set (Ici N),
    ∃ hU : U ⊆ S.regionalSourceNeighborhood hN a,
      IsOpen U ∧ a ∈ U ∧
        Continuous (fun b : U ↦
          S.regionalSourceCoordinates hδ hN Zfamily a
            ⟨b.val, hU b.property⟩)
```

This is the explicit neighborhood continuity that a local implicit-function theorem can provide. The proof uses the same base packet `(Zfamily a).tube_data`, the restriction of the same `regionalSourceParameter`, and the same zero at every parameter. It does not infer a continuous neighborhood from a lone `ContinuousAt` premise. The implementation is a new additive consumer; no published tube, core continuity, or family source was altered.

## 5. Keep the same nonstationarity threshold and quotient points

Let `A : TrineRegionalFamilyData D δ` be the forgetful family, and retain an already supplied common nonstationarity package:

```lean
N_NS : ℝ
hNSNeck : A.neck ≤ N_NS
hNS : ∀ b ℓ (hℓ : N_NS ≤ ℓ),
  (A.recoveredStrip hδ b ℓ (hNSNeck.trans hℓ)).Nonstationary
```

Here `hδ : 0 < δ` is the original positive-weight proof. If C does not yet include nonstationarity, use `A.exists_nonstationaryNeck hδ` once, after installing finiteness of the complete original carrier, and retain that one returned package. Do not repeatedly select fresh nonstationarity thresholds when attaching different consequences.

For each branch on `Ici N_NS`, use the same regional zeros

```lean
fun a : Ici N_NS ↦ A.zeros b a.val (hNSNeck.trans a.property)
```

and the same native recovery

```lean
fun a : Ici N_NS ↦ A.recoveredStrip hδ b a.val (hNSNeck.trans a.property)
```

Their complete compactified maps are equal by `TrineRegionalFamilyData.recoveredStrip_map`. Provided `S_b.neck ≤ N_NS` and the exact fixed-source continuity predicate, apply:

| Existing API | Conclusion for these same objects |
|---|---|
| `S_b.continuous_regionalZero_physicalMap_on_ray` | Continuity of the literal full-square physical maps |
| `S_b.continuous_regionalZero_nativeStrip_map_on_ray` | Continuity of the actual constructed native maps |
| `S_b.continuous_regionalZero_recovery_on_ray` | Continuity of any supplied native recovery with the same literal map, in the original induced strip topology |
| `S_b.continuous_regionalZero_quotient_on_ray` | Continuity of the original quotient points of the same recovery with the same supplied `hNS` |

For the quotient theorem, pass `hNS b a.val a.property`. The resulting quotient function is exactly `A.quotient` with the corresponding threshold proof.

If the producer uses the weaker local-neighborhood consumer, it already gives the same global physical-map continuity. Native and quotient continuity then follow directly by the original topology, without first proving continuity on each entire gauge neighborhood: transport that physical continuity along the supplied complete-map equality `hg`, apply `continuous_induced_rng.2` to the same `g`, and compose `(isQuotientMap_stripPoint D input output).continuous` with the resulting continuous nonstationary subtype map. These are precisely the two topology steps already used in the family corollaries; no new native or quotient geometry is required.

Usually C's common start already dominates all `S_b.neck`, so every later `N_NS` does as well. If the eventual record does not explicitly provide this domination, establish it from the retained data or restrict once further past all source necks using the complete-carrier finiteness. Keep the original `N_NS`, `hNSNeck` and `hNS`; use their restrictions by transitivity. A later threshold only restricts the same family.

Different proofs of the same inequality or of nonstationarity are proof irrelevant. This handles harmless variations in composed threshold proof terms. It does not identify two independently chosen correction states, tubes, source data or right inverses.

## 6. Compact escape on the same quotient family

For a prescribed family of compact subsets of the original unbroken quotients,

```lean
Kcompact : ∀ input output, Set (StripModuli input output)
hKcompact : ∀ input output, IsCompact (Kcompact input output)
```

the preferred same-threshold consumer is

```lean
A.exists_neck_quotient_outside_compacts
  hδ N_NS hNSNeck hNS Kcompact hKcompact
```

It requires `[Finite (TrineHeightBrokenConfigurations D)]` and returns `T ≥ N_NS` such that, for every `ℓ ≥ T` and every original member `b`, the exact point

```lean
A.quotient hδ b ℓ (hNSNeck.trans (hT.trans hℓ))
  (hNS b ℓ (hT.trans hℓ))
```

lies outside `Kcompact b.1 b.2.1`. The quantifiers are `for each prescribed compact family, one later threshold works for every original member`. This is not a single threshold simultaneously avoiding every compact set.

At the originally selected local datum `D = F.data a`, use

```lean
originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts
  hε hπ F a hPacket A hδ N_NS hNSNeck hNS Kcompact hKcompact
```

with the SAME `OriginalLocalPacket` witness. The theorem derives finiteness from that packet's full isolated fibres and the four-chord equivalence of the same height datum. It calls no datum selector and does not change `F`, `a`, `δ`, `rate`, the original before-datum cap, or the proof that the original weight lies below that cap.

If another lane supplies native representatives `g` with exactly the same maps, the more general

```lean
A.eventually_recovery_outside_compacts
```

works for every such `g` and every nonstationarity proof. The single-branch theorem

```lean
I.tendsto_cocompact_regionalZero_recovery
```

works along any cofinal indexing filter, using the same zeros, original-source norm bound and exact native map equality. `I.not_tendsto_regionalZero_recovery_unbroken` additionally excludes convergence to any unbroken quotient point along a nontrivial cofinal filter, without assuming the quotient Hausdorff.

Neither compact escape nor these cofinal consequences use fixed-source coordinate continuity, class addition, energy addition or an index-two premise. Continuity and escape attach independently to the same family. After obtaining an escape threshold, restrict the already continuous quotient curve along the natural later-ray inclusion. If a separate common source-neck threshold was needed, take the maximum with it and use the original `hNS` by transitivity.

## 7. Concrete missing attachments when the producer lands

The remaining work should be expressed against the producer's actual declarations:

1. Define a six-field forgetful map from its **already selected** per-neck zero to `TrineRegionalZeroData`; prove literal tube, offset, correction and physical-map readbacks, preferably by `rfl` wherever the actual record permits.
2. Define its complete-carrier `TrineRegionalFamilyData` view using its common threshold, original moving-source exponential bound and original branches. Retain the original cap/rate/gauge/slice witnesses outside that forgetful view.
3. Project the exact full-neighborhood predicate or the now-supported explicit smaller-neighborhood predicate from the producer's actual continuity theorem. Check the original gauge identity and the norm convention explicitly. The generic smaller-neighborhood assembly is implemented; the projection from the as-yet unavailable producer record is not.
4. Bind the existing common nonstationarity package once. Apply physical/native/quotient continuity and the same-threshold compact escape consumer to the identical regional family and representatives.

No adapter can honestly be advertised as already present for Claude's actual record until that record and theorem names are available. If all fields arrive in the recorded form, the first two items are data projections plus the existing exponential-limit theorem; the third is a theorem-shape attachment, not missing Floer analysis.

The resulting statement is a continuous family in the original native quotient which escapes every compact subset at long neck. It does not by itself prove neck injectivity, local fullness, a quotient chart, extension to a compactified broken-moduli space, or a collar homeomorphism. Those are separate statements. No manuscript edit is suggested by this handoff.

## Exact source fingerprints used

Checkout HEAD during the final API read: `81b1b1c3ba03318290d8bcda731ed33bbb68c2c0`.

| Source under `JainFirst/Pairwise/` | SHA-256 |
|---|---|
| `NativeTrineRegionalEscape.lean` | `8fef1a50e0c7e308f734199dc5fbcc75f64e695ae67913bc4b6f2fd81ff12955` |
| `NativeTrineRegionalEscapeFinite.lean` | `f91afa92d69f244d54973252a8444056bdb2f151ca1fd126cb272eec59e00d6f` |
| `NativeTrineRegionalEscapeSelected.lean` | `83b8e1a2afb104263fb50b890b44d2616da181b1befa8167fb6138b67567f53f` |
| `NativeTrineRegionalContinuityFamily.lean` | `af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4` |
| `NativeTrineRegionalContinuityLocal.lean` | `d3c436a7f9763d05494650cded754c3ce27f3949ce204738b75dabd23385443d` |
| `NativeTrineRegionalFamilyFinite.lean` | `bb01e4bcd4c6d27c72607183e40007b90dd216d254f0d614b672642f822e85fd` |
| `NativeTrineRegionalFamilyValues.lean` | `038121c90b5522238fd27edf12876f8d87bf9b1bd3f641ec1c88ac061ed245ba` |
| `NativeTrineRegionalZeroData.lean` | `6ba4458332a5d96970d1ceb6b0ba7545915a4bac7ce65e5bc9845bcf6454dd7e` |
| `NativeTrineRegionalZeroNewton.lean` | `69ef4cef75c934683fdfc43ab4fd626dbf3a5364428d1ea0f68d752a6852d3e9` |

