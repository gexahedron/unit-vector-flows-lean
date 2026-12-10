# Independent review of ReferenceReadout compiler repair

## Exact reviewed source

Reviewed root workspace `JainFirst/Unconditional/RelativeIdentityRegularity/ReferenceReadout.lean` with SHA-256 `4c6590312764b1eb6cabe698d9c6c3f29c7d3642425f9ea7f3d3f5799bdb59b7`, against published baseline `4da664e1774e49ae75aa5289488bc2ec683f588a`. The changed source was uncommitted at review time. This note records independent source-level mathematical and contract review, not a compiler result.

The author of the compiler repair was the root agent. The paper-audit agent reviewed the diff, full source, original jet/background definitions, and the accepted main finite-state readout's instance pattern. No source edits or Lean processes were performed by this reviewer.

## Verdict

No mathematical change of norm, metric, weight, frame, reference tube, datum, endpoint, section or target operator was found. The repair is an elaboration/visibility correction. The two smoothness lemmas retain their mathematical conclusions and remove only unused typeclass assumptions.

## Canonical norm identity

The source definition in [CobordismFixedBoundarySpatialBackground](https://github.com/gexahedron/unit-vector-flows-lean/blob/57f24704ded209067fedc2274e8fd002353759b1/JainFirst/Pairwise/CobordismFixedBoundarySpatialBackground.lean) is the abbreviation

```lean
CobordismFixedBoundarySpatialJets E W =
  CobordismFixedBoundaryFeatures E W ×
    ((ℝ × ℝ) →L[ℝ] CobordismFixedBoundaryFeatures E W)
```

The repair's local `NormedAddCommGroup` and `NormedSpace ℝ` instances both unfold precisely this abbreviation and then call `infer_instance`. They use the existing canonical product and continuous-linear-map operator-norm structures induced by the same supplied E/W structures. There is no replacement norm formula, scaling factor, equivalence, changed topology, new basis or norm-comparison hypothesis.

This is the same instance construction used in accepted main [CobordismFixedBoundaryFiniteStateReadout](https://github.com/gexahedron/unit-vector-flows-lean/blob/57f24704ded209067fedc2274e8fd002353759b1/JainFirst/Pairwise/CobordismFixedBoundaryFiniteStateReadout.lean), under `finiteStateReadoutJetsAddGroup` and `finiteStateReadoutJetsSpace`. The corresponding feature instances there are likewise obtained by unfolding and inference.

The original `C.background` field in [CobordismFixedBoundaryNativeSectionData](https://github.com/gexahedron/unit-vector-flows-lean/blob/57f24704ded209067fedc2274e8fd002353759b1/JainFirst/Pairwise/CobordismFixedBoundaryNativeSectionData.lean) has target `CobordismFixedBoundarySpatialJets E W`, and its exact-readback field equates it to the original physical feature and its derivative. With the canonical product norm exposed, the unchanged argument

```lean
(norm_snd_le (C.background z)).trans (C.background.norm_coe_le_norm z)
```

bounds the derivative component by that same original background's sup norm. It is not a comparison between two independently chosen metrics. Lean validation must still verify the intended definitional/typeclass identifications.

## Other changes

- `import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground` exposes the defining abbreviation for the required unfolding. It adds no mathematical premise.
- Qualifying `JainFirst.Pairwise` and `JainFirst.Pairwise.NativeSelectedContinuationSection` resolves the reported ambiguous namespace opening while retaining the intended declarations.
- `contDiff_certifiedReferenceFiniteReadout` omits unused finite-dimensionality instances for E/W and the unused ambient `IsManifold` instance. Its proof remains composition of the stored smooth readout with finite projections.
- `contDiff_certifiedReferenceSourceClock` omits unused E/W finite-dimensionality instances. Its proof remains smoothness of the same pair of projections.
- The existence construction, original `C.S`, the radius inequalities, coefficient domain, background exactness, and all original selected witnesses are unchanged.

These two local instances are new originating declarations and must be included by the exhaustive origin/export/recursive-axiom inventory. The two generalized smoothness lemma signatures should be reconciled with the resulting compiler exports. No acceptance status should be inferred from this source review alone.
