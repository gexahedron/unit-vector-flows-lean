# Independent source review: original ordinary endpoint readouts

**Result: source-level mathematical and API review PASS. UNCOMPILED research.**
This review found no concrete mathematical error or import/API blocker in the
three frozen candidate files. It is not a Lean build, kernel acceptance, an
executed axiom audit, or acceptance of a completed splice operator comparison.

## Exact source reviewed

The source checkpoint is
[`43724351ba365f8816e2f35cd0c21f66daa7513d`](https://github.com/gexahedron/unit-vector-flows-lean/commit/43724351ba365f8816e2f35cd0c21f66daa7513d).
The files are under
`docs/research/continuation-readout-retention-6e96/ordinary-endpoint-candidate/JainFirst/Pairwise/`.
Each public GitHub file was independently read and its complete UTF-8 bytes
matched the reviewed copy.

| File | SHA-256 | Lines | Source-written declarations |
| --- | --- | ---: | --- |
| `NativeContinuationPreglueOrdinaryReadoutUniform.lean` | `eab05a1e282b48d7461d460c0cc2f9a2480f9050112cbe5b0dc953c20ebeb072` | 210 | 1 public theorem, 2 public definitions |
| `NativeContinuationPreglueOrdinaryReadoutFrame.lean` | `efd79983dce89488db353491ae23edd1e3ce1b50b870b31cd501acc04ee5e66c` | 235 | 5 public theorems, 4 private theorems |
| `NativeContinuationPreglueOrdinaryReadoutCollars.lean` | `2127b09a3d942b03841c0a9592b2086c6baa1014a7eaebda14bd99d1fd753412` | 295 | 12 public theorems, 1 private theorem |

These are source-command counts: 18 public theorems, 2 public definitions and
5 explicitly private helper theorems. No count of actual generated constants
or observed axiom dependencies is inferred from them.

The original author records remain unchanged: `REVIEW.md` has SHA-256
`00276a3f58cde29c742ee7686510cc3d37e71163d3193bacd730799718fc36ae`,
and `PROVENANCE.json` has SHA-256
`a8153a2ad375ce3397b3db09654add7cfdc0d8f93030e336b828f73042ec1655`.

## Dependency and visibility checks

All eight production inputs listed in the original provenance matched their
Git blobs and SHA-256 values at
[`feb57f942cde3a9e2825a4074706e3d4eaa96a40`](https://github.com/gexahedron/unit-vector-flows-lean/commit/feb57f942cde3a9e2825a4074706e3d4eaa96a40):
`SelectedSection/Interfaces`, `SelectedSection/Planes`,
`StageRegularity/Frame/SpatialRecoveryEstimate`,
the three original spatial coefficient domain/coefficient/identification
modules, `ContinuationBreakingFrames/Interfaces`, and
`ContinuationPreglueResidual/Norm`.

The earlier research helpers were read at their public checkpoint
[`699ac7db27c579499da9676246437a509d352369`](https://github.com/gexahedron/unit-vector-flows-lean/commit/699ac7db27c579499da9676246437a509d352369).
The exact inputs are:

| Logical module suffix | SHA-256 |
| --- | --- |
| `NativeContinuationPreglueReadoutUniformJets` | `5d3c8fea5d4273395d4b458f1d08c7355aec767d0fa6b9cd0b9a54cd5f31e8f4` |
| `NativeContinuationPreglueReadoutRegionalFrame` | `b316d186d09fd2300d19b5405200b237ebd94553d68e15296b72b7397530da0f` |

The analytic input is the corrected `RegionalReadoutJets` implementation at
[`4dd8c3d1a9bb53528d3d1195623e15d55562dca2`](https://github.com/gexahedron/unit-vector-flows-lean/commit/4dd8c3d1a9bb53528d3d1195623e15d55562dca2),
SHA-256 `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`.
Its later successful fresh validation at source `823065e09d10b0251c770b0f399ce9424fd15f50`
and [run 48500224010](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48500224010)
does not compile these three research files or their other research parents.

The source directly uses `import all` for the private compact first-jet helper,
the private readout derivative smoothness helper, the closed-strip translation
identity, and the two private preglue frame identities. Their exact signatures
fit the applications inspected here. The helper
`exists_uniform_compactReader_firstJet` takes a compact subset of an open
smoothness domain and a bound on the true source derivative, then returns a
constant before the source map is quantified. The preglue identities identify
the actual vertical derivative and its actual Gram left inverse at fibre zero.
No assumed estimate is hidden in these private interfaces.

## Uniform bounds before the preglue member and shift

The two displayed finite fields retain the literal original
`CompletedPhysicalSection C`. The forward expression is the preglue readout's
Gram left inverse composed with the ordinary ambient vertical derivative at
the shifted original feature. The reverse expression uses the existing
ordinary spatial reader composed with the preglue vertical derivative.
The proof does not identify the ordinary reader with a newly selected reader.

The ordinary feature range is compact because it is the range of the original
continuous feature map on the compact square. The original spatial
coefficient-domain theorem puts this entire range at fibre zero inside its
open domain. The auxiliary radius obtained in that proof only certifies
membership at zero; it neither changes `C.tube.radius` nor replaces
`C.tube`.

The proof constructs both comparison expressions as smooth maps on a product
of open readout domains containing `A.featureSet × L`. Injectivity on the
first factor is exactly `A.readout_injective`; ordinary reader smoothness on
the second factor uses the original coefficient domain. Compactness then
bounds both expressions and their derivatives on this fixed product.

For each later preglue member and shift the actual feature map is

`z ↦ (stripMap W.features z, χ_C (z + (shift, 0)))`.

Its first derivative is bounded by
`max A.jetBound (2 * ‖C.background‖)`. The first bound is the literal
`W.features_deriv_le`; the second uses the original true bounded first-jet
background and its equality certificate. Longitudinal translation preserves
the closed strip, so `fderivWithin_comp_add_right` and the exact strip
translation lemma give the derivative at the translated point. The proof
uses the full source derivative, including both source directions, rather
than only a longitudinal derivative.

Consequently `B ≥ 0` is chosen before every `centre`, `W`, and `shift`.
The weight, original planes, and ordinary linearization remain those already
carried by `C`. Finite-dimensionality of the preglue feature space `F` is an
explicit specialization supplying the required proper jet space. It is not
a disguised frame bound.

## Actual frames, inverse maps, and named trace planes

The four private ordinary helpers derive the original centre's coefficient
domain membership, its zero-coordinate physical map, its vertical derivative,
and its reader identity. They use `C.compactTube_eq`, `C.map_zero`, the
original tube/frame relation, and the original spatial coefficient
identification theorems. The physical point and frame remain those of this
same `C`.

The two public frame identities require exactly the stated physical
coincidence at the evaluated point:

`stripMap u.map (z + (shift, 0)) = stripMap centre z`.

At that point they identify the finite fields with the opposite compositions
of the actual original ordinary frame and actual preglue frame. The inverse
theorem then cancels these continuous linear equivalences in both directions.
It does not infer surjectivity from injectivity of an ambient vertical map.

The two trace theorems use the literal original mixed-stage lower and upper
branes. `C.centre_boundaryPlanes` identifies the source plane at
`s + shift` with the tangent space of the named stage brane, and
`Wstage.lower_tangent` or `Wstage.upper_tangent` identifies the target
plane with that same tangent space after physical coincidence. The proof
therefore retains the correct shifted source location and both trace sides.
No equality of brane supports is used as a substitute for a tangent-plane
identity.

## Literal negative and positive far collars

All collar wrappers use the existing `NegativeBreakingFrames` or
`PositiveBreakingFrames` and the same original `C`. Their physical
coincidence is supplied by the production `beyond` field; it is not an
additional hypothesis about the whole preglue.

| Collar | Ordinary source point | Closed far region for frame/inverse/trace identities | Strict region for physical germs and derivatives |
| --- | --- | --- | --- |
| Negative | `z + (R, 0)` | `z.1 ≤ -(R / 2) - 1` | `z.1 < -(R / 2) - 1`, with `z ∈ openStrip` |
| Positive | `z - (R, 0)` | `R / 2 + 1 ≤ z.1` | `R / 2 + 1 < z.1`, with `z ∈ openStrip` |

The source-germ proofs explicitly intersect an open far half-plane with the
open strip. On that neighbourhood they rewrite the actual preglue centre and
original ordinary centre using their existing centre-map equalities, then
apply the production physical collar equality. Equality of the ambient
derivatives follows from those genuine local germs and the ordinary
translation derivative formula. The distinction between closed-region
pointwise identities and strict-region neighbourhood identities is preserved.

The residual-zero conclusions use the original `off_splice` certificate,
with the required absolute-value inequality derived from strict far
membership. They make no global solution claim about the preglue. The final
trace wrappers derive their physical equality from `beyond` also at both
closed-strip boundary heights, retaining the literal stage branes and the
correct source shifts `s + R` and `s - R`.

## What this review does and does not establish

The three modules faithfully connect finite readout bounds to the actual
ordinary component and literal far collars. No replacement endpoint,
replacement chart, new spectral parameter, reduced original tube radius,
global physical-map equality, assumed bounded frame transition, or global
residual-zero hypothesis was introduced. This review found no paper mismatch
requiring a correction in this scoped result.

The uniform finite fields are defined and bounded beyond the physical
coincidence region; their interpretation as mutually inverse frame changes
is only proved on the stated coincidence regions. The collar package does
not prove a coefficient defect estimate on the splice window, a completed
weighted multiplier conjugacy, a weighted translation isometry, a phase
identity, a sliced inverse, an index statement, or surjectivity transfer.
Those remaining conclusions need their own formal arguments.

This is an independent review of source mathematics and the inspected pinned
interfaces. No proof source, production controller, contribution manifest,
cache, or compiler output was changed to perform it.
