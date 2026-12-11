# Original regularity witnesses and directional same-state transport

**Source-only audit and implementation checkpoint. No Lean compilation or fresh
acceptance is claimed.** The action `continuation-maps--breaking-sliced-inverse`
remains Open. The code owner in this checkpoint is
`JainFirst/Pairwise/NativeSelectedContinuationReadoutDirectionalConjugacy.lean`.

Production source is pinned to
`916e927b6bdb9dde0f3dc155eb1594edf171711c`. The historical supplemental family
selection sources discussed below are pinned separately to
`f9691f0cf20b22a9636b25900da09c86de7cd0a0`; they are research sources, not a
claim that their nine-case caller has been promoted or compiled.

## The final original witness is generally off centre

The actual production selector does **not** prove x = 0 at the final generic
parameter a.

| Stage | Exact production declaration | What it supplies |
|---|---|---|
| Initial chart | `exists_actualCompactContinuation_regularChart` in RegularityCompact | A chart centred at its requested native pair (a,u). |
| Local regular parameters | `RetainedNativeChart.exists_localRegularParameters` in RegularitySelection | For a nearby zero q=(x,a), returns the SAME C and q.1=x. Its centre need not be q. |
| Full carrier | `exists_dense_nativeRegularAt_of_retainedCharts` | Uses a countable native open cover and the local regular sets. The resulting regular witness comes from a covering chart. |
| Regularity record | `NativeRegularAt` in RegularityData | Stores C, x, actual map, zero, Fredholm/index and onto at (x,a). It stores neither x=0 nor C.centreParameter=a. |
| Property-preserving variant | `NativeRegularAtWithChart` and `exists_localRegularParameters_withChartProperty` | Keeps Property C under the SAME C,x binders. Its proof returns C,hProperty,q.1; it does not recenter q. |
| Physical readout at the state | `ChartReadoutGeometry.atNativeSolution` | Keeps the exact C,x. Applies original full end jets to the represented native v, deriving its physical first-jet bound. |

The decisive local proof is the original `hRegular` construction:
`⟨C,q.1,…,hOn⟩`. The property-preserving version is
`⟨C,hProperty,q.1,…,hOn⟩`. Neither operation chooses a chart centred at the
nearby q. Merely retaining extra facts about C.centre cannot turn that q.1 into
zero.

## Incoming and final callers use this same selection

The exact practical production paths are:

1. **ordinaryToIncoming**:
   `residual_retainedOrdinaryToIncomingPhysical_regular`
   in RegularityIncoming reads the same retained physical cylindrical spectrum
   and the original ordinary spectrum. The latter is transferred only across
   the equality
   `nativeTraceEndStageBrane_false_eq_nativeStageBrane` and the identical full
   chord path. It calls `residual_compactTraceEndPhysical_regular`.

2. **incomingToOrdinary**:
   `residual_retainedIncomingToOrdinaryPhysical_regular` uses the reversed
   original full endpoint roles and the same exact brane cast, then calls the
   same physical compact regularity adapter.

3. **compact final**:
   `residual_retainedCompactCylindricalFinal_regular` in RegularityCompactEnds
   reads `retainedCompactCylindricalFinalSpectra` for the literal final chords.
   It calls `residual_compactTraceEndFinal_regular`, whose lower brane is
   `chordFinalLowerBrane A Vertex`, with its genuine transported Lagrangian
   embedding. It does not use the physical lower brane as a proxy.

The Physical/Final adapters in RegularityCompactCases both call
`residual_braneCompactContinuation_regular`. The named-brane adapter creates
the actual SmoothEmbedding wrappers, proves full BraneData equalities, and
changes only endpoint membership proofs and boundary support labels. It then
calls the compact initial chart constructor. Finally its residual theorem calls
`residual_nativeRegularAt_of_retainedCharts`, which has the off-centre
quantifiers just described.

The family-wide finite/countable intersections and the original
PaperFamilyRegular nine-case assembly preserve the same parameter a. They do
not improve the x quantifier.

## The precise constructor retention point

`exists_fixedSphereProduct_nativeContinuationSection_withGeometry` in
FredholmCompactChart returns one tuple containing S, Ψ, L, the actual finite
coefficient record, original side/tangent statements, compact readout T,
length function, full-radius readout, background jet, Ft and its
`SphereStripCertifiedTails` proof.

`exists_actualCompactContinuation_regularChart_withReadoutGeometry` uses this
literal tuple, constructs one `RetainedNativeChart`, and retains the six-field
readout certificate. It uses Ft/hCert in proving its centre Fredholmness, but
does not expose the entire certified-transport tuple in its final result.

A supplemental initial constructor could retain that tuple without changing the
old theorem. It would still describe C's centre. Retaining it alone does not
solve the actual arbitrary-x directional obligation, so this checkpoint does
not spend a new theorem on that incomplete route.

## A same-state route that avoids new x-tail assumptions

The accepted actual readout machinery already has exactly the needed
weight-independent geometry:

* `retainedReadoutFibreMap` constructs a genuine `StripFibreMap` in either
  direction from the two literal readouts at C,x and C',y.
* Its bounds come from the original strict state margin, whole original
  radius, compact feature range and the represented native map's full end
  jets. No frame, inverse-frame or frame-jet bound is an extra hypothesis.
* Both boundary-plane maps and closed-strip inverse identities are already
  proved for the same actual physical map.
* The `StripFibreMap` structure has no weight parameter. Its same fields can
  therefore be completed at weight zero with `sourceEquiv … 0 le_rfl 4`.
  This does not alter either original chart or its original δ.
* `continuationReadout_geometricFirstJet` proves the full four-term covariance
  at the actual native zero, at the current family parameter a, including the
  product-rule derivative terms.

The new theorem
`exists_continuationReadout_directionalCoefficients` uses
`RetainedReadoutAt.exists_stateCoefficient` twice to construct the actual
bounded symbols N and N'. These are chosen before every directional slope.
It retains their exact raw readbacks, their equality to the original completed
derivatives at (x,a) and (y,a), and both identity longitudinal slots.

Let F be the actual forward field. The geometric theorem gives

```text
N'(z)(jet_F(z) j) = F(z)(N(z) j).
```

The first slot of the complete jet is literally F(z)j.value. Therefore for
every real slope α,

```text
(N' - α·value)(z)(jet_F(z) j)
  = F(z)((N - α·value)(z) j).
```

This is proved using the actual directional-symbol readbacks and the full
`stripFibreJetField_apply` formula. There is no constant-frame assumption:
the longitudinal and transverse derivatives of F remain in the other two
slots. No condition |α|≤δ is needed for this algebraic comparison.

The production `stripJetOperator_intertwines_fibreMap` promotes the identity
to the actual unweighted completed operators. The actual inverse fields give
continuous-linear equivalences e and t. The proof explicitly recovers

```text
D  = t.symm ∘ D' ∘ e
D' = t ∘ D ∘ e.symm.
```

Composition with these equivalences proves Fredholm equivalence; the production
surjectivity transport proves onto equivalence. Neither Fredholmness,
surjectivity, directional inverse, nor covariance is an input premise.

## How this connects the compact physical result to original C,x

The following is now a concrete caller plan, with the remaining implementation
work distinguished from proved source:

1. Keep the supplied original C,x, current a, six-field g, actual native v and
   original onto property.
2. At that same (a,v), use the existing one-shot compact constructor to create an
   **auxiliary reference** C',0, retaining its complete original constructor
   tuple while it is available. This does not change the original C,x.
3. Transfer original onto to the reference centre with the already proved
   `continuationReadout_originalDerivative_surjective_iff`. Identify its
   derivative with the literal stored centre operator by its original
   `state_derivative`.
4. Apply the frozen compact physical theorem at
   `0eff3b9199c229c689b229a347430281b88ddf7c` to that supplied reference tuple.
   It retains the genuine nonzero endpoint potential and derives every
   |α|≤δ directional Fredholm/inverse result.
5. Identify the reference centre's exact three-term symbol with the full
   four-term state symbol at y=0. This is a finite zero-state chain-rule
   readback, not an operator-equality-to-symbol-injectivity inference.
6. Apply the new same-state directional conjugacy to return Fredholmness to the
   **original** N at C,x. Original onto and the original N longitudinal slot
   then give its directional right inverse by the production directional
   gauge theorem.

Steps 1/3 and all geometric/analytic inputs of step 6 are existing production
APIs. The new source discharges step 6's full all-slope conjugacy. The compact
directional source in step 4 is still uncompiled. The literal combined caller,
its auxiliary tuple packaging, and the centre-symbol readback in step 5 are not
yet implemented in this checkpoint. No hFred-for-all-slopes premise is inserted
in their place.

The original six-field g still must be retained at the initial selection. The
historical ReadoutBranes/Incoming/CompactEnds/Paper supplemental wrappers use
the already proved property-preserving Sard theorem with
`Property C := Nonempty (ChartReadoutGeometry incl C)`. They preserve the same
generic parameter and same C,x when forgetting that property. The weak original
NativeRegularAt alone does not retroactively provide g.

## Verification and limits

There is one public theorem and no new public definitions or private helper
theorems in the new owner. Its C/x/C'/y binders are declaration-local. It
constructs both actual symbols and uses original finite-dimensionality only to
derive the necessary completed-space instances. All inputs and primitives are
read from exact production source; there are no research-module imports.

The full public source, its parent/tree and branch, the original selection
sources, and API hashes are recorded in PROVENANCE.json. No Lean/Lake, cache,
source ref outside the new research branch, controller, paper or blueprint is
changed. No initial or final weak witness is enriched or reselected.
