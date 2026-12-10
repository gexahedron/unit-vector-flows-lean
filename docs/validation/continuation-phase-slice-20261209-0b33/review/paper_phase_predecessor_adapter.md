# Paper phase contract: exact remaining predecessor attachment

## Source checkpoints

The complete phase output is implemented in:

- `JainFirst/Unconditional/ContinuationPhysicalPhase/PaperPhaseContract.lean`
- Helper commit: `18c04a459a557c00db3907c918d2815f21bd31e3`
- Git blob: `0330a1279688175854fe663479e99337d02f78f4`
- SHA256: `cb66890ca5eef4560af17c78f0a92145e7f82ed27aba7deb66bd8c2e8fd96431`

The predecessor interface was checked read-only against PR134 commit
`36b150cad95f67da2dd14a0b91942531d300764c`:

| Upstream source | Git blob |
|---|---|
| `EquationNativeContinuity.lean` | `c27c6eb2d20fcb4049903870141f0a7a3fa61255` |
| `Retained.lean` | `36a4f0c11a7cff32004d4f5fcc84cc003af4853d` |
| `CompactSelection.lean` | `d1f3c10fd99e4bdc8ff0365d707fadcc565174a3` |
| `FramesNaturality.lean` | `738ccb034fe87a7af68c9deef8cf71173b96e513` |

These upstream files have not been imported into the normal owned roots.
This note records the remaining integration adapter; it is not compiler
or final-action acceptance.

## Output already constructed

`OriginalPhysicalPhaseSlice` explicitly includes one fixed original
reference tube and its full-radius physical chart, an intrinsically
smooth physical covector with compact support in the open strip and
normalization against the actual longitudinal derivative, and a fixed
continuous physical phase on an open neighborhood containing the
original component. The phase vanishes at that component.

For every later original neck it includes a continuous linear functional
on the literal `StripW1p δ planes 4`, nonvanishing and surjectivity,
a closed kernel of exact algebraic codimension one, and exact pullback
of the fixed physical phase for every state in the original tube region.
It also retains original native-gauge availability and local dual-norm
continuity through every supplied original gauge carrying native C0.

The four signed constructors prove this output from existing compact
and moving phase records. `PaperPhaseContract` and
`paperPhaseContract` cover all nine original `PaperContinuation`
constructors, every stored member, both breaking signs, and every
originally matched nonstationary autonomous component. They take the
literal supplied `RetainedPaperFrames` value as an argument and select
only physical references inside it.

## The exact predecessor interface

`PaperPhasePredecessor` is a nine-case predicate on that same supplied
retained value. Its compact and moving branches contain only:

1. Whole-fibre physical readout naturality, before the base/gauge
   quantifiers.
2. At every original base parameter, an original continuous weighted
   source gauge having the native C0 contract for the same tube family.

It contains no physical phase conclusion and no feature-continuity
premise.

The original fixed weight is an index throughout. The new predecessor
predicate is instantiated with the supplied proof `hδ : 0 ≤ δ`;
upstream retains the same gauge before quantifying over such proofs,
so its quantifier order is stronger than needed.

## Adapter 1: retain the C0 clauses of the same native C1 witness

For the original framed-section family `W`, gauge `G` and original
weight proof `hδ`, the target is:

```lean
HasLocalGaugeNativeC0 (fun q ↦ (W q).tube) G hδ
```

Given upstream `HasLocalGaugeNativeC1 W G hδ`, its proof body is just:

```lean
  obtain ⟨ρ, hρ, N, hN, hbase, hregion, _hSmooth, _hC1, hnative⟩ := h
  refine ⟨ρ, hρ, N, hN, hbase, hregion, ?_⟩
  simpa only [ContinuationEquationContinuity.gaugeNativeMap] using hnative
```

This preserves the exact gauge, positive radius, neighborhood, base
membership, region inclusion and joint native-map continuity. No
existential reselection or radius reduction is needed.

## Adapter 2: readout naturality of the same compact/moving family

The upstream compact `CompactReadoutNatural S.coefficients` contains
a base readout, its whole-fibre law, and the identity with the original
coefficient readout. The corresponding owned conclusion follows from
the existing proved helper:

```lean
  obtain ⟨base, hbase, hread⟩ := hNatural
  exact clockIndependentDisplacementReadout_of_base base hbase hread
```

The upstream `FullFibreReadoutNatural S.baseReadout` for moving families
is definitionally the unbundled full-fibre law used by
`RetainedMovingPhasePredecessor`.

For each original matched pair, use the same upstream naturality proof.
For each base, unpack its existing `⟨G, hG⟩`, retain that G, apply
Adapter 1 to `hG hδ`, and return it as the native C0 availability witness.

## Adapter 3: all nine branches on the same retained value

A theorem from upstream `PaperRetainedIsContinuous ... problem T`
to owned `PaperPhasePredecessor ... hδ problem T` is a direct case
split on the same nine constructors. Eight cases apply the compact
retained adapter pointwise to each stored member; `selectedMoving`
applies the moving adapter pointwise. It does not construct T.

Applying `paperPhaseContract` to that projected predecessor produces
the complete phase output on T. In particular, after the upstream
dependency is accepted, instantiate T with its explicitly certified
`continuousRetainedPaperFrames ... hδ problem` and use
`continuousRetainedPaperFrames_continuous`. The phase construction
then uses that very value.

## Remaining acceptance work

The phase source and the adapter must pass the repository's unchanged
fresh build and exhaustive theorem/constructor audit. The small
upstream adapter belongs after the actual predecessor dependency is
available; importing an unmerged copy into ordinary roots is unnecessary.

The source-level mathematical attachment has no additional feature
retention obligation. The native C0 probe argument proved in the owned
modules supplies the actual alignment's operator-norm continuity from
the clauses already retained upstream. No paper correction is indicated
by this interface audit.
