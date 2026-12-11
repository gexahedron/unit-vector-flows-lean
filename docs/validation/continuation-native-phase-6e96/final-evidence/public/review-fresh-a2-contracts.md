> Derived public copy: the local producer locator is omitted. Mathematical
> conclusions and source/log identities are unchanged. Original review SHA-256:
> `f49afd3aa3f6a529d82567a2027c586ee71559d0b680f161b6987d942c11268e`. The complete original remains local.

> This review records local acceptance. Public delivery omits the full original
> receipts, detailed inventories and binaries; see ../publication-status.md.

# Fresh a2 native phase contract review

Reviewer: `native_review`. Result: **PASS for the scoped contract interpretation below**.
This is a read-only examination of the fresh elaborated audit transcript and its
exact source. It is not a new compilation or a claim that the full continuation
sliced-inverse action is complete. That action remains **Open**.

## Exact scope and provenance

- Source commit: `a2ae09d7d84d13c684900b2116b5cf7790c09717`.
- Source tree: `2e0a9295724aae837b06dacae0ecefef66e61429`.
- Fresh producer: the exact source commit above; the local locator is omitted.
- Reviewed log: `logs/JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAuditScan.log`.
- Log SHA256: `f391e177e0af08587609059af75b409da33a29d55d6441f86be025840d9e39f9`.

I compared all nine source files below byte for byte with their Git objects at
the pinned commit. All matched. I read the four actual `CONTRACT` bodies, the
seven `PlateauCoefficients` public types, the common finite-carrier type, both
physical-family bound types, and the corresponding source definitions/proofs.
I also re-read `spatialCoefficientFirstJet` and the retained collar derivation.
The audit contains 46 `PUBLIC`, 4 `CONTRACT`, 109 `AXIOMS`, 8 `ORIGIN`, and one
`TOTAL` record. The total records 42 required theorems and four definitions.
All 109 axiom records have `unsafe = false`, `partial = false`, and only the
allowed axioms `propext`, `Classical.choice`, and `Quot.sound`.

I did not author the four definitions or the finite-carrier theorem.
I authored `PlateauCoefficients`: for that module this document is a fresh
elaborated-contract and source-identity check, not an independent review of my
own mathematical argument. The root reviewer supplied its independent
mathematical review. The separate evidence reviewer owns the complete build
receipt, import/input/output-hash verification, and publication acceptance.

All filenames in this table have prefix
`JainFirst/Unconditional/ContinuationBreakingSlicedInverse/`.

| Source | SHA256 |
| --- | --- |
| `PhaseBound.lean` | `7b312d39cf3492fc54d87ddd142eb46780ecb4c57d0208f0f8e7b9681a2aadfd` |
| `PhaseAttachment.lean` | `fc47b980550979ac4bd111aceb95fff10194965a90b29f30ab52d262e2ac756d` |
| `PhaseColumn.lean` | `fa97eb2fdae47dc9c25e059dc6c022aff0570c7471909bdf209407777abf8fae` |
| `PhaseColumnResponse.lean` | `c828ce48360bc625f44f25662efda7c7da5a27d1bff7e71028fe64df4545bba6` |
| `PhaseFinite.lean` | `ed7c9b46223dec8b74ac2d98a630192a50d8db80c3c7621e7c312d2de3e5141a` |
| `PhaseColumnOperator.lean` | `cf8a6b15dac53d0c2c7ca9e4219e1dc96cd3d5b357da1885e3c8f5f1b2f6ea53` |
| `PlateauData.lean` | `f0affa418aaaaf7ad40e2429a6657da9e3fc67ba6dde8069fe959a99f84de4ff` |
| `PlateauCoefficients.lean` | `6dba7a643c52032588b8afa23d65c5193c00ea6f66cc2e12d96a377dd73c3a24` |
| `PhaseAuditScan.lean` | `5cc761db4e4a55cddaa8b9bd486ce6b5cb5babdb3f208fa9ec2c946fe31c925f` |

## Four actual definition bodies

1. `physicalDirectionalSource` is the existing
   `stripDirectionalSource δ 0 α ... P 4` applied to the supplied original
   state `v : StripW1p δ P 4`. Its actual premise is `|α| ≤ δ`.
   It preserves `P` and lands in the zero-weight source.
2. `physicalPatchedColumn` applies the existing `nativeFibrePatch 4 a b` to
   that state, then `stripWeightGauge 0 δ Q 4`. The supplied patch has domain
   planes `shiftedStripPlanes P a` and target planes `Q`. Thus the body
   retains the original state, actual translation and patch, and original
   positive-weight target. The associated value formula retains the smooth
   square-root weight factor; it is not replaced by the nonsmooth absolute
   exponential.
3. `phaseColumnDensity K ξ w` is literally
   `K.cutoff w * K.covector (ξ w)`. The signed density and original test remain
   intact. Normalization and signed-response estimates retain their stated
   integral premise; no positive-density premise is silently inserted.
4. `physicalPatchedColumnMap` is literally
   `ContinuousLinearMap.toSpanSingleton ℝ (physicalPatchedColumn ...)`.
   It is the real rank-one map of the same completed column. Its norm and
   operator-defect statements do not introduce a different column or assume
   that the actual differential defect is small.

The displayed body fingerprints are respectively `1115388151`, `698729679`,
`1222521313`, and `3053066401`. They identify the audited body records; the
cryptographic provenance is supplied by the source and transcript SHA256s.

## Common finite carrier and physical-family attachment

`exists_common_physicalPhase_bounds` quantifies `[Finite ι]` on the whole
supplied carrier, allows a different normed fibre `E i`, and fixes every
original `K i` and the same `δ ≥ 0` before obtaining one positive `B`.
The order is `∃ B > 0, ∀ i e a planes, ...`: the bound precedes every member,
isometric alignment, real shift, and target trace-plane choice. Both the
scaled norm bound and the unscaled `B * exp (-δ * |a|)` bound hold for the
same source functional. This includes the empty carrier and does not assert
a common bound for an arbitrary infinite breaking space or unbounded
nonisometric alignments.

The two `PhaseAttachment` family types retain all three substantive
premises: `0 ≤ δ`, the all-displacement reference-chart identity on the
original test support and tube ball, and equality of the supplied linear
functional with the original physical phase on the tube region. Their
alignment is an isometry. The conclusion derives a bound; no norm bound on
the family is a premise. These are conditional physical attachments, not a
construction of the required geometric readback for every future family.

## Same-tube coefficient and first-jet contracts

All seven public `PlateauCoefficients` types retain the same supplied
`T : SpatialStripTube I δ planes`. The endpoint-pair coefficients on the
right are expressed in that same tube, with its same frame, radius, planes,
and weight. There is no independent component/regularity chart selection.

The first theorem gives equality of both coefficient functions in every
fibre displacement, including their common zero extension outside the tube
ball. Exact Hamiltonian equality holds at every target value, so it identifies
the actual Hamiltonian function used in the zeroth residual. The fibre
derivative theorem is the true `fderiv` equality induced by function equality;
it does not independently assert differentiability at a boundary point.

The neighbourhood theorem identifies the full existing expression

```
j_s + G(z,x) j_t + D G(z,x) (0,j_0) tx + D_x F(z,x) j_0.
```

It retains arbitrary background displacement `x`, transverse state `tx`,
and raw variation jet `j`. In particular the derivative of the principal
coefficient is retained: no `dJ` contribution is discarded. The joint
principal derivative follows from genuine local equality in `(z,x)`;
the fibre derivative of the zeroth coefficient follows from equality of
the entire fibre function.

The four signed applications require only the original negative/positive
all-neck preglue certificate, `R ≥ start`, and the correct closed exterior
inequality. The retained splice windows give the wider half-collars
`s ≤ -start/2 + 1` and `s ≥ start/2 - 1`. Those contain a source
neighbourhood even at the exterior boundaries `s = -R/2 - 1` and
`s = R/2 + 1`. Consequently no additional exact-collar premise or larger
neck threshold is introduced.

## Remaining boundary

These contracts provide exact same-tube coefficients, real completed columns,
their phase response bounds, and finite-carrier phase constants. They do not
identify the retained endpoint operator with a separately selected regularity
witness, construct the two bounded frame transports, prove the actual
equation defect is small, or supply a full sliced inverse. No onto, index-one,
global neck-uniform inverse, or unconditional full-action claim follows from
this review.
