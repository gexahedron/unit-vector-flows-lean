# Independent source review of the shared finite-H readout construction

Reviewer: `paper_gap_review`. This is an independent mathematical and source
review of the four new dual-readout modules, not a successful Lean compilation
or final original-contract acceptance.

**Source/contract result: PASS for the stated construction.** The code constructs
the two bounded source features on one retained inverse centre, certified frame
and compact tube, chooses their common radius before constructing the weighted
tube, and preserves that same tube through the actual frozen derivative and
original-packet wrapper. No equality of the two source clocks, arbitrary chart
transition, or assumed index/Maslov equality is introduced.

## Radius and feature construction

`FiniteHDualReadoutRadius` keeps the original small source feature with cap
`T + 1`, using the maintained physical-feature budget theorem unchanged. It
constructs a second compact source clock with cap `|T| + 2` and proves the larger
feature's full first-jet bound using the additive independent-cap helper. The
physical gauge clock, inverse centre, frame and ambient map slots remain the
same in both features.

The physical readout's definition ignores the bounded source-coordinate slot.
It depends on the physical taper, original compact base feature and state
displacement. Thus the proof's reuse of centre vertical injectivity for the
larger feature is a literal definitional equality of the relevant functions;
it does not identify the two bounded clocks or assume their derivatives agree.

The small coefficient domain uses the original smooth retraction neighborhood
`O`. The large domain instead uses the explicit `ambientSphereOpen`. The proof
establishes membership using the actual compact tube's zero readout and the
shear's preservation of nonzero sphere coordinates. It does not assume that
the arbitrary small retraction neighborhood is shear invariant.

Both positive coefficient radii are obtained before invoking the retained raw
tube constructor. The chosen radius is their positive minimum. The existing
`exists_finiteH_fixedCompactRaw` producer is then invoked exactly once, at that
radius. Both domain inclusions are restricted by the corresponding ball
inclusions, and both exact physical readbacks use that one `Raw` and its literal
gauge postcomposition `S`. No earlier selected tube is replaced or shrunk after
its index certificate has been produced.

## Retained joint readout record

`FiniteHJointPhysicalReadout S T` retains the compact larger-clock feature and
its smoothness, the smooth physical readout, smooth bounded-source projection,
the exact `|T| + 2` clock identity, the readout equality at every displacement in
the whole radius of `S`, and the actual bounded first-jet background with its
open coefficient domain. The domain is explicitly the injective normalization
domain over `ambientSphereOpen`.

These are constructed geometric section inputs. The record contains no
Fredholm index, relative Maslov formula, assumed joint coefficient family, or
comparison with an independently chosen chart. Its constructor fields should
be printed by the existing exhaustive Audit, since the inductive head alone
does not display those fields. That concrete audit addition was sent to the
root agent.

## Local chart and original packet

`FiniteHDualLocalChart` differs from the maintained local producer only in
calling the new common-radius constructor and retaining its additional joint
readout result. Its call to the original `finiteH_stateIndex_of_originalGeometry`
still uses the unchanged small-clock feature and its actual background. It
returns the literal Fréchet derivative, original weighted residual, normalized
analytic packet, full physical map, complete ends, moving sides and tangent
readbacks on the same constructed `S`.

`FiniteHSelectedDualLocalChart` preserves the original families, their supplied
selected parameters, supplied relative parameter, original packet weight,
nonnegative neck including zero, complete chord paths, canonical absolute
taper and certified frame. The original end package constructs its spectra and
jets; the normalized-end tangent statement is still derived from the exact
same original physical frame. The new joint record survives alongside all those
outputs. No arbitrary peer reference frame is silently assigned a rotation
certificate, and the neck-to-zero reference gauge is not confused with the
absolute outgoing-profile inverse centre.

## Final original relative-index composition

`FiniteHDualPhysicalRelativeIndex` obtains both charts from the new selected
dual-readout producer. Its relative analytic-loop and original collared Maslov
composition is unchanged from the existing physical pair theorem. It preserves
both independent nonnegative necks, all original selected and relative
parameters, full common ends and original positive weight. In addition to the
actual physical sections, residuals and derivative-index formula, it returns
`FiniteHJointPhysicalReadout (S i) (T i)` for each of those exact final tubes.
The readout constructors therefore reach the displayed original relative-index
identity rather than ending as disconnected existence results.

## Exact correspondence with the peer coefficient theorem

I read `moving_coefficients_of_retained_readout` in
`JainFirst/Pairwise/NativeRelativeContinuationSectionMovingCoefficients.lean`.
Its exact Git blob is `4a09262d8a14d6d47b9794abe4b2d722e560724f`, obtained directly
from the public repository's blob endpoint. The current PR #173 file listing
also reports that same blob. The theorem constructs both coefficient maps and
their four smoothness/native-readback obligations; it does not take those
obligations as assumptions.

For either final strip, let `C : FiniteHJointPhysicalReadout (S i) (T i)` be its
retained readout witness. The input correspondence is literal:

| Peer coefficient input | Produced input on the final tube |
| --- | --- |
| `Index`, `X` | Original remaining dart type, original finite `Feature` product |
| `W`, direction, form, `hform` | Original buffered window, direction, native form and its proved nondegeneracy |
| `Kplus`, `Kminus`, `bplus`, `bminus` | The same supplied original comparison families and their selected parameters |
| `δ`, `planes`, `S`, `T₀` | Original packet weight, final trace planes, literal `S i`, and actual `T i` |
| `readout`, `hr` | `C.readout`, `C.readout_smooth` |
| `clock`, `hc` | `C.clock`, `C.clock_smooth` |
| `χ`, `hχ` | `stripMap C.compactFeature`, `C.feature_smooth` |
| `hClock` | `C.clock_eq`, with exact cap `|T i| + 2` |
| `hRead` | `C.readout_eq`, on the entire radius of `S i` |
| `background`, `U` | `C.background`, `C.backgroundDomain` |
| `hBg`, `hJet`, `hDomain` | `C.background_mem`, `C.background_jet`, `C.coefficientDomain` |

The record additionally provides `backgroundDomain_open` for the completed
section theorem. The coefficient theorem constructs the canonical ambient
normalization internally; it requires no equality with the small feature's
arbitrary retraction neighborhood. Its output is expressed using
`relativeMovingTube W forward (S i) (T i) p.1` and the literal original
`translatedData` family. At the reference parameter, the maintained same-tube
adapter therefore concerns exactly the derivative already computed here.
There is no missing frame selection, clock equality, radius change or native
readout premise in this correspondence.

This is a source-level cross-PR interface verification. These four modules do
not import or invoke the peer's pending coefficient module, and this review
does not count its proof as compiler-accepted. Assembling that invocation with
the existing same-tube derivative theorem remains an integration and compiler
step. The peer's separate default existential tube is not retroactively
identified with this one, and no arbitrary-frame certificate is recovered
after erasure.

The independent-cap helper was authored by this reviewer, so this report does
not count as an independent review of that helper. Its separate independent
review is `review-finite-h-variable-cap-independent.md`. Compiler acceptance
and final Audit evidence remain pending for these new sources.

## Source bindings

| Source | SHA-256 |
| --- | --- |
| `FiniteHDualReadoutRadius.lean` | `269d3836de85d304d125771b4e901bc7cbcf5970b237038cb653aa806e663b9e` |
| `FiniteHDualLocalChart.lean` | `50f5d36556d3b8135177d704b612fc18c5b233c12be5f1242528be2348391119` |
| `FiniteHSelectedDualLocalChart.lean` | `5ee09e4db082b12bd5d03249e3da1749433df6b30eb06f33b03a279319467e1e` |
| `FiniteHDualPhysicalRelativeIndex.lean` | `beddb1a38b19e3587f6f0fa9be0800df2bc0c11dfc5e2054f6230a81cbe4a0c8` |

The companion JSON binds these sources, the relevant maintained constructors
and readout definitions, and this review document.
