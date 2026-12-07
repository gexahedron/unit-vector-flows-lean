# Independent final source-repair review at the frozen checkpoint

Date: 7 December 2026. Reviewer: the independent `contract_review` agent.

## Disposition and review boundary

**Mathematical source verdict: accepted.** All implementation repairs
from the originally reviewed publication
`3206b3f8197da84e581c58d167fa37143a792f84` through the frozen source
checkpoint below preserve the accepted endpoint-cap construction and
the exact numerical endpoint-area correction construction. No material
conclusion is weakened, selected object is replaced, hypothesis is
added, or family/parameter range is narrowed. Two chain theorems retain
the previously reviewed removal of an unused manifold instance.

The original action dispositions are unchanged: after the separate
strict compiler, exhaustive audit, and source/artifact gates pass,
endpoint-caps merits **Conditional** on its original selected-collar
input, and endpoint-area-bound merits **Conditional** on its original
endpoint-caps input. Neither merits an unconditional selected-data
status from this contribution.

This document reviews source repairs. It does not certify compiler
outputs, independently authenticate producer pass reports, or claim
that the two contribution audits and evidence gates have completed.
It does not edit proof source or blueprint status.

The earlier `source-review.md`, `area-contract-review.md`, and
`compiler-repairs-review.md` remain historical records at their stated
source versions. This report supplies the bounded bridge to the exact
repaired versions below.

## Frozen checkpoint and provenance

The inspected checkout was at
`4f906a19a3bd94e71a307deaab68393ee1b5fc67`, following
`83c7ff9a` and the original source publication `3206b3f8`. At the
fingerprinting checkpoint, the only additional implementation working
tree changes were in `ActualSewing` and `ActualWindowArea`, included in
the hashes below.

Before final fingerprinting the reviewer coordinated with `paper_audit`,
the owner of these diagnostic repairs. That owner confirmed the sources
were frozen and supplied the matching `ActualSewing`, `ActualCaps`, and
`ActualWindowArea` hashes. The owner also agreed to notify the reviewer
before further edits. The reviewer independently hashed all eleven
implementation modules and both audit sources and compared their bytes
with the published baseline.

The source owner reported a strict pass for the frozen `ActualSewing`
version. Other producer build reports remain part of the separate
executable evidence process; a reported pass is not used as a substitute
for this mathematical comparison or for artifact validation.

### Eleven reviewed implementation hashes

All paths in this table are under `JainFirst/Pairwise/`.

| Source | Frozen SHA256 | Change from `3206b3f8` |
| --- | --- | --- |
| `NativeContinuationEndpointRelativeCaps.lean` | `fbce15eb46d9aef74ffbb6f23ceda8a86b7b072a64f60854d1297c8a09f996e4` | Explicit clock/slice definitions and notation |
| `NativeContinuationEndpointRelativeSewn.lean` | `c9ac7ae4f10413c51841f6a340a4889580ef2966f693df764dbbe43b7432999e` | None |
| `NativeContinuationEndpointActualSewing.lean` | `b3e2c660a7d08a87182489d6ccc4945cf8eeb68d35f1a95ff0d278ca2e0ee64d` | Explicit types/definitions and elaboration repairs |
| `NativeContinuationEndpointActualCaps.lean` | `6ad40ea6972b3faca4d32c4290c2bab1b78c330ce3185ef0b101b8bc2f9826f1` | Explicit original ambient/model types |
| `NativeContinuationEndpointActualChain.lean` | `1f658d81ff374e724c7e89a08584f49ba1724a22482daa239defe1587bd975e5` | Definition visibility and unused-instance omission |
| `NativeContinuationEndpointActualChainApplication.lean` | `415a9a67c66d4a4d9f13834db7f44095a60e819ad37583c48fbdd8762a9cddf3` | Explicit original ambient/model types |
| `NativeContinuationEndpointRelativeApplication.lean` | `0c324e212ad2188d3f0716f4cbc895d155e7fe256f11cdf6cb813a1b3a19200c` | Parenthesized buffered-window projection |
| `NativeContinuationEndpointActualChainArea.lean` | `ccaecb1ff6f2795cfde26b220a0b17817aee3519eb708b2feddaa6bc34905e00` | None |
| `NativeContinuationEndpointActualWindowArea.lean` | `0e35445c633be7a2224e1779ea5efede7e12358e64471548e478dc11597a04b7` | Explicit original types and definition visibility |
| `NativeContinuationEndpointActualArea.lean` | `8e0e0080c03d206689be021361fd0bb358b5317db2364a2e068babd869b0afe5` | Explicit original ambient/model types |
| `NativeContinuationEndpointActualAreaApplication.lean` | `c62409dc8dba258f7d809f53f3b5cd95b15210ee3db73e96bdd7e2e792b8826d` | Explicit original types and buffered-window notation |

### Audit source fingerprints

The two audit source files are byte-identical to `3206b3f8`:

| Source | SHA256 |
| --- | --- |
| `NativeContinuationEndpointActualAudit.lean` | `55ced76be261c449967b6ab6ce9321f561fa8c708817ca63a48d14f04ed940b6` |
| `NativeContinuationEndpointActualAreaAudit.lean` | `b716ba9999605803bfcd94de53dcd182e9934c7d6bc5f252a95c121bfaf99df3` |

These are source fingerprints only. Successful execution and the
observed declaration/recursive-axiom inventories remain separate gates.

## Assessment of every repair category

### Explicit original product types

`ActualSewing`, both relevant variable blocks of `ActualCaps`,
`ActualChainApplication`, `ActualWindowArea`, `ActualArea`, and the
generic original-cap block of `ActualAreaApplication` replace local
notation in variable declarations with its explicit expansion.

The target remains exactly

```lean
CobordismFixedBoundaryAmbient (ι → UnitSphere)
```

and the model remains exactly

```lean
(((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
```

This is the same parenthesized product as the original `M` and `I`
notations: one complex planar coordinate, the original pair of sphere
models, and the complete remaining sphere product. Lower/upper
supports, complete input/output path spaces, and endpoint chart types
still use that same target and model. The same `ι` is retained
throughout. No factor is discarded, no ambient target or form is
replaced, and no new chart, regularity, or smoothness hypothesis is
introduced.

The generic change-of-variables lemmas in `ActualWindowArea` retain
their original arbitrary-manifold scope; the explicit product spelling
occurs only in the actual-window specialization. The selected-family
binders and conclusions in the final applications are unchanged by
these expansions.

### Literal collar name resolution and unfolding

`ActualSewing` adds `import all
JainFirst.Pairwise.NativeContinuationBoundaryCollarCore`. Both relevant
simplifications explicitly name
`NativeContinuationBoundaryCollar.collar`, the actual full-product band
already intended and reviewed.

In `actualCollaredSquare_eq_endpointSewnPath`, this exposes the same
native band formula. In `actualSewnWindow_lower_mem`, the former bare
`rfl` is replaced by simplification of `nativeCollar`, that same full
collar, `stripMap`, the existing zero-transverse readback, and the local
longitudinal coordinate. The proof still identifies the actual lower
window side with `nativeCollar ... (c, 0)` and then applies
`nativeCollar_zero_mem`. It does not substitute a different map or
weaken the boundary-membership conclusion.

The full band continues to retain the original compact boundary
coordinates, the original moving clock, and the outgoing/incoming
profiles. The original upper-half map and full endpoint paths are
unchanged.

The upper-branch rewrite replaces `if_neg ht` by `ite_eq_right ht`,
expressing the same branch condition. The continuity proof of
`actualSewnParameterHomotopy` renames a local proof variable from
`hλ` to `htime`; its formula, endpoints and continuity conclusion do
not change. The transverse parameter and its homotopy remain the same
ones already reviewed.

### Window-area definition visibility

`ActualWindowArea` adds body-visible imports for the existing
`NativeContinuationBoundaryCollarCore`,
`NativeContinuationBoundaryCollarArea`, and `StripEnergyClass` modules.
These expose the definitions used by its literal readbacks and final
`rfl` conversions. They do not modify any definition or supply a new
area, integrability, or convergence premise.

The product substitutions, positive orientation, within-derivative
strip density, half-sewing decomposition, literal physical band,
finite-rectangle integrability proof, and conversion to the existing
`fullArea` definition are unchanged. The reviewed equality between the
actual smooth window integral and the original physical strip plus
actual collar area is therefore preserved exactly.

### Previously reviewed clock, slice and window-notation repairs

The `RelativeCaps` changes remain exactly those assessed in
`compiler-repairs-review.md`: the intended selected-comparison clock
is fully qualified; `AgreesOnSlice` unfolds to both literal Hamiltonian
and complete tangent-endomorphism agreement from the same exact-tail
witness; and the projections of the same buffered window are
parenthesized.

`RelativeApplication` and `ActualAreaApplication` retain the same
`FixedLower`, now spelled using `(WB).outgoingProfile`. `WB` still
means `NativeCylindricalAdmissible.bufferedWindow W`, and the same
`LowerFibre` is used. No original lower support is replaced or enlarged.

### Chain definitions and unused instance

`ActualChain` retains the previously reviewed body-visible import of
`StripRelativeClassSquareCore` and the omission of an unused
`[IsManifold I ∞ M]` instance from `polygonClass_eq_ofChains` and
`polygonClass_boundary`. Their conclusions and all same-chain/seam
data are unchanged. Those two statements are slightly more general,
with no weakened construction and no added premise.

The actual signed sum remains negative cap plus finite window minus
positive cap. Its labelled sides and complete seam cancellation are
unchanged. Neither audit source changes in this repair set.

## Retained witnesses, scope and quantifiers

The reviewer compared the complete implementation diff against
`3206b3f8`, not merely the latest working-tree patch. The substantive
public application statements continue to retain:

- The exact original retained datum and `OriginalPacketCylindricalWeight`,
  with no new weight or family selection.
- The same comparison families, `Kfirst`, `Ksecond`, `bfirst`, and
  `bsecond`, and literal two-independent-parameter `translatedData`.
- Both comparison directions, every finite `T >= 0`, and every pair
  of relative parameters, without norm or neck cutoffs.
- Complete input/output chord paths, all compact factors, original
  lower/upper supports, and the existing `edge notin s` hypothesis.
- The same original chart pair and the same cap record, cut sequences,
  actual `collaredSquare` readbacks, canonical smooth window and
  canonical signed ambient chain.
- Charts before the area allowance and the varying neck, relative
  parameters and strip. The eventual cut index may still depend on
  the strip and neck; no family-uniform convergence threshold is
  asserted.

The numerical correction remains exactly

```text
integration(canonical capped-window ambient chain)
  - actualStripAndCollarArea at the same two cuts
  = negativeSewnArea - positiveSewnArea.
```

Its convergence to zero and arbitrary positive allowance remain the
same conclusions on the same caps. The repairs add no supplied bound,
decay estimate, confinement estimate, regularity, class equality or
integration hypothesis.

## Original actions and exact remaining conditions

The inspected catalogue still contains the original unchanged
statements and input arrows. The action records are currently Open;
this review recommends their post-validation disposition, rather than
changing them.

### Endpoint caps

Statement:

> Construct the required endpoint caps for the same actual full-product
> continuation strip.

Keep its original inputs `cylindrical-continuation-energy--fixed-boundary-collar`
and `cylindrical-test-curves--member-chords-finite`. After validation,
use Conditional with the exact remaining original-route condition:

```json
{
  "node": "cylindrical-continuation-energy--fixed-boundary-collar",
  "hypothesis": "The original selected-data application of the fixed-boundary-collar action: the required retained continuation members and relative homotopy tracks are represented by the same one-way family and the literal translatedData Kfirst.family Ksecond.family bfirst bsecond T c family for every nonnegative T, retaining the original datum, packet weight, full chord paths, boundary labels and both selected base parameters."
}
```

The source constructs the actual collars, caps, seams and chains on
those representatives. The condition records the unchanged original
selected-family application of the upstream action; it is not a new
supplied-cap or supplied-collar premise in the final theorem.

### Endpoint area bound

Statement:

> The endpoint area corrections for the same actual full-product caps
> admit one uniform bound for the required family.

Keep its original inputs `cylindrical-continuation-energy--endpoint-caps`
and `cylindrical-window`. The latter remains Formalized at the inspected
checkpoint. After validation, use Conditional with:

```json
{
  "node": "cylindrical-continuation-energy--endpoint-caps",
  "hypothesis": "The original selected-data application of endpoint-caps for the same retained continuation members and relative homotopy family, with the original datum, packet weight, full chord paths, selected base parameters, charts and cuts retained at every nonnegative neck."
}
```

The exact finite-window and actual-chain numerical correction gap is
discharged in the reviewed source. The preserved condition carries
the original selected-object route; it does not add a supplied area
conclusion to the final construction.

No prerequisite is removed, no original action is restated as a
generic supplied-family theorem, and no new regularity or
class-identification arrow is required for these two constructions.

## Boundaries that remain unchanged

This contribution still does not prove a whole-strip class identity,
invariance under changing cuts, an invariant
`PolygonClass.areaEvaluation` identity, a Maslov/Fredholm comparison,
or the complete continuation-energy theorem. Those original actions
retain their separate obligations. No manuscript correction is
required by the accepted constructions or these elaboration repairs.

This mathematical acceptance applies only to the eleven implementation
hashes recorded above, supported by the unchanged historical reviews.
Any further diagnostic-driven source change requires a bounded
comparison before the final source/evidence record is accepted. Strict
compiler receipts, exhaustive actual-origin audit results, and exact
artifact binding must still be supplied by the validation lane.
