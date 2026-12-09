# Independent source review: retained native K indices and selection

Reviewer: ownership_and_target. The four reviewed consumer/selection sources were authored by paper_gap_review. The reviewer did not implement their mathematical proofs.

## Verdict

PASS for the stated source-level contracts, with compiler and axiom checks pending the qualified build worker. This report does not certify kernel acceptance, close the blueprint action, establish an absolute grading, or identify an arbitrary earlier selected chart with a new one.

The companion JSON binds exact source hashes. The finite-H consumer review hash binding has also been refreshed after its two namespace-only corrections.

## Exact theorem coverage

### Same retained centre operators

`RetainedKNativeRelativeIndex.lean` applies the actual original-packet relative-index theorem to the supplied retained charts themselves. The substituted coefficients are exactly `C.coefficients`, transported only across the equality of the original centre parameter. The operators in the conclusion are exactly `C.stateLinearization`. The geometric predicate binds the actual tube, planes, compact tube, physical gauge and certified frame to the supplied original map; the original common clock can be used because its required bounded-clock readback is already supplied by that predicate. The lower/upper tangent and support facts come from these same charts, at state zero.

The existential theorem constructs the two original atlas charts with the strengthened maintained producer. It retains each exact centre parameter and full centre map, every original complete input/output chord, the original family and weight, and the geometric certificate. The chart already contains its original section, full joint derivative, joint surjectivity and native zero homeomorphism. It does not construct an unrelated physical section and then assert index equality with the chart.

The generic centre theorem has no separate `C.centre.map = u.map` premise. This is not a hidden mismatch: its physical compact-tube geometry is explicitly around the supplied `u.map`, and the called original-tube theorem reads the literal operator on that physical tube. The existential theorem additionally retains the centre-map equality explicitly.

### Fixed-chart local regular selection

`RetainedNativeRegularSelection.lean` keeps `C` as a parameter in `RetainedNativeRegularAt`. The local proof follows the maintained Sard–Smale argument field-for-field, with the fixed C removed from the existentially erased part. The actual represented state is in the same smooth core; its map, zero, Fredholm derivative, surjectivity and equality to this chart’s centre index are retained.

The equality of indices near the centre is obtained from continuity of the actual state block and the open Fredholm locus with locally constant index. It is not inferred from the zero-set homeomorphism. The zero homeomorphism is used only to recover the native solution whose map agrees with the represented state. The all-parameter endpoint jets already in C then ensure this state is in the smooth core.

The global dense Gδ and residual forms preserve an arbitrary geometric certificate of the very chart used by each local cover member. The proof does not switch charts after selection, and does not weaken the full original native carrier to a chosen list of solutions.

### Off-centre original class and actual derivative

`RetainedKNativeRegularIndex.lean` combines each fixed chart’s proven centre index with its actual represented-state index equality. The original collared class of the represented map equals the centre class by the same-tube radial physical homotopy. The entire ordered exterior chord paths and the unchanged original clock are fixed. Equality of closed-difference subtypes follows from equality of their underlying signed classes; no reference path or cylindrical degree is replaced.

Its low-level theorem explicitly takes the same-centre index equalities. Its regularity consumer obtains those fields from `RetainedNativeRegularAt`, and retains the actual states, zeros, Fredholm state derivatives and surjectivity. The new global theorem below discharges that regularity input from the local selection proof.

### Geometry-instantiated global K theorem

`RetainedKNativeSelection.lean` constructs dense Gδ sets for the original two K families using the original packet and the actual strengthened chart producer. It retains each chosen chart’s geometry at its own centre before the local regularity selection is applied. For every original solution at every parameter in the displayed sets, it returns actual retained charts and represented states, with literal derivatives satisfying the original relative Maslov formula. Geometry and index equalities are produced internally, not passed as final hypotheses.

## What the selection does and does not say

For a fixed original parameter and a fixed retained chart that already has the displayed geometric certificate and `RetainedNativeRegularAt` witness, the off-centre theorem computes that exact chart’s exact represented derivative. For arbitrary original parameters, the centre theorem constructs original-centred charts and computes their centre indices, without claiming their state blocks are surjective.

The dense-Gδ theorem selects from a strengthened regularity set and returns the certified charts as part of its result. It does not prove that an independently earlier parameter choice lies in this new set. It also does not recover the geometric certificate of an earlier existentially selected chart after that certificate has been erased. Using the strengthened global selection in an existing downstream selector requires retaining/intersecting the new property at selection time, or proving a genuine additional relation to the earlier witness. No arbitrary chart-transition theorem is silently used.

These distinctions match the source statements. They should remain explicit in publication and blueprint status notes.

## Lean source inspection

Inspected dependent chart/plane/operator parameters, full chord orientation, same-family parameter substitution, brane definitions, the paired copied-end constructions, exact state tuple unpacking, and the local Sard–Smale comparison with the maintained source. No source-level mathematical mismatch was found. Large typeclass reductions and definitional brane identifications still require compiler validation; no additional compiler was launched by this reviewer.

## Hashes

- `JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedNativeRegularSelection.lean`: `9597c8475f5f91bff7af4ce8832400d6b4cd54b2a2f13ca9d67af0e93eca825e`
- `JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedKNativeRelativeIndex.lean`: `057b4037a34d8d9ed8f2089e59725676f62dda13bcaac748ce2e0529f4e34555`
- `JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedKNativeRegularIndex.lean`: `2d169ba236ab2c9e99aa569719afa48d82bc353ff9b4ab4c91ecf5a46042f41a`
- `JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedKNativeSelection.lean`: `1126c90d71938ca6e35c8bf1a69a68134a1207e0c96b508a99e7326ff349ec57`


## Explicit variable-binder recheck

Rechecked the later `EndFamily` / `EndMembers` variable binders after the author expanded the hygienic `hRef`, `Up`, and `hUp` abbreviations to their literal original terms. This changes neither mathematical statement nor proof scope. The source hashes above and in the companion JSON now bind the expanded source.
