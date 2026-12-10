# Literal readback of all nine paper continuation families

## Result and validation scope

Source review by `/root/proof_frontier` on 2026-12-09, originally against repository HEAD
`3eb60a23986d7d89dcd1d07fb291cbe7cac7f8c5` and the implementation files present during that review.
The source references below are tied to immutable proof commit
`59e0bf14c8c872203a3bc781060c29c121901cfb`. The complete nine-constructor mathematical
readback was independently rechecked against that commit through the GitHub connector by
`/root/paper_gap_review`, who reported source-level agreement for all nine rows.

**Every constructor of `NativeSelectedContinuationRegularity.PaperContinuation` stores a
family whose literal `.family` field can be passed to
`ContinuationLimitUniqueness.admissibleFamily_native_limit_unique`.** In every case,
the supplied parameter is the original continuation member parameter `c`, and the
datum is literally `D := K.family.data c`. No replacement family, selected member,
endpoint datum, support, or boundary track is needed. The index-one theorem has the
identical substitution, retaining the caller's index function.

This is a source-level family/interface check, not a Lean compiler receipt.
`Paper.lean` exports the stronger theorem for every admissible family; it does not
currently export a separately elaborated nine-constructor `PaperContinuation`
eliminator. The original local source-hash companion was lost on workspace restart;
no unavailable hash companion is asserted as evidence. This report was recovered
from the recorded edit text and its source references were independently rechecked
at the immutable proof commit above.

## Common substitution and notation

For all nine rows below:

- The theorem's `F` is the constructor's **stored `K.family`**.
- The theorem's `parameter` is the original continuation member **`c`**. Some
  existing compact predicates name this parameter `b`; this is only bound-variable
  notation.
- Its continuation datum is **`K.family.data c`**, definitionally, without using
  `AdmissibleContinuationFamily.data_def` or reconstructing a perturbation.
- Its negative and positive exactness proofs are the original fields
  **`K.family.exact_negative c`** and **`K.family.exact_positive c`**, on `Iic 0`
  and `Ici 1` respectively.
- `Am` is the negative/output endpoint datum; `Ap` is the positive/input endpoint
  datum. The input chord is a chord of `Ap`; the output chord is a chord of `Am`.

Notation below follows the existing paper constructors:

```text
hRef       := Native.Slice.Block.productStructure_compatible (Dart E)
Up         := manuscriptUpper hR edge
hUp        := manuscriptUpper_compatible hR edge
WB         := NativeCylindricalAdmissible.bufferedWindow W
Physical i := originalHeightData hRef Up hUp a i
Final i    := originalFinalData hRef Up hUp a i
G0         := G.vertexConstraint
S s        := edgeStage s
Y i        := nativeTraceEndStageBrane hR (Fact.out : R < 1 / 8) edge i
Y0 i       := (Y i).support
Lf i       := chordFinalLower (Physical i) G0
A p s b    := retainedData hQ W p s b
T d        := NativeCylindricalSelectedComparison.movingLowerTrack
                G edge hRef Up hUp WB a d
U s        := (upperBrane edge hR s).support
```

`nativeTraceEndFamilyChord ... P i` uses
`range (nativeTraceEndStageParam ... i)` as its upper support. This is
definitionally `Y0 i`: `nativeTraceEndStageBrane_support` is proved by `rfl`.
`mixedStageChord G P s` is an abbreviation for
`HamiltonianChord P G0 (S s)`.

## Constructor-by-constructor datum and family mapping

The first eight constructors store `K : CompactContinuationFamily Am Ap`.
Their family field has exactly the type

```lean
AdmissibleContinuationFamily (cylindricalContinuationBetween Am Ap)
  Am Ap univ univ
```

Thus the target perturbation regions are the original `univ, univ` in all
eight compact rows.

| Original constructor | Negative/output datum `Am` | Positive/input datum `Ap` | Original parameters retained besides continuation member `c` |
|---|---|---|---|
| `ordinary Pminus Pplus s K` | `Pminus.data s` | `Pplus.data s` | Both supplied ordinary families, stage `s`, original `ordinaryAxes`, `F`, `aL` |
| `compactPhysical i K` | `Physical i` | `Physical i` | Original full index `i : Finset E × Bool`, height `a` |
| `compactFinal i K` | `Final i` | `Final i` | Same index `i`, height `a`, and original final-time frame |
| `ordinaryToIncoming P s K` | `P.data s` | `Physical (s,false)` | Supplied ordinary family `P`, stage `s`, original height |
| `incomingToOrdinary P s K` | `Physical (s,false)` | `P.data s` | Same original data, reverse direction |
| `selectedCompact pminus pplus i K` | `Q.data pminus i` | `Q.data pplus i` | Both supplied compact parameters `pminus,pplus` and index `i` |
| `ordinaryToSelectedIncoming P s p K` | `P.data s` | `Q.data p (s,false)` | Supplied ordinary family and compact parameter `p` |
| `selectedIncomingToOrdinary P s p K` | `Q.data p (s,false)` | `P.data s` | Same supplied data, reverse direction |
| `selectedMoving s he p b forward K` | `A p s b` | `A p s b` | `s`, original proof `he : edge ∉ s`, compact parameter `p`, retained cylindrical parameter `b`, direction `forward`, and original buffered window `WB` |

The ninth constructor's stored field instead has exactly the type

```lean
AdmissibleContinuationFamily (ContinuationData.ofStripData (A p s b))
  (A p s b) (A p s b)
  (NativeCylindricalSelectedComparison.cylindricalOpenPerturbationRegion edge WB)
  (NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB)
```

These moving target perturbation regions are the original planar projection
preimages of, respectively, the interior and the closed rectangle
`window (WB.C + 3) (WB.H + 1)`. They are not replaced with the compact rows'
`univ` regions. The family theorem is polymorphic in both regions and keeps them
as stored.

The retained moving datum itself is definitionally
`(retainedFamily hQ W p s).data b`. It is passed as the endpoint datum already
stored in `K`; **`c` is a third parameter**, for the continuation family. Neither
`p` nor `b` is changed or selected again when applying uniqueness.

## Literal tracks and original full-chord supports

The following table keeps the actual full-chord presentations in the existing
regularity predicates. A pair denotes the lower and upper support. A constant
track is written `const L` for `fun _ => L`.

| Constructor | Central tracks `(lower, upper)` | Negative/output chord supports `(Lm0,Lm1)` | Positive/input chord supports `(Lp0,Lp1)` |
|---|---|---|---|
| `ordinary` | `(const G0, const (S s))` | `(G0, S s)` | `(G0, S s)` |
| `compactPhysical` | `(const G0, const (Y0 i))` | `(G0, Y0 i)` | `(G0, Y0 i)` |
| `compactFinal` | `(const (Lf i), const (Y0 i))` | `(Lf i, Y0 i)` | `(Lf i, Y0 i)` |
| `ordinaryToIncoming` | `(const G0, const (Y0 (s,false)))` | `(G0, S s)` | `(G0, Y0 (s,false))` |
| `incomingToOrdinary` | `(const G0, const (Y0 (s,false)))` | `(G0, Y0 (s,false))` | `(G0, S s)` |
| `selectedCompact` | `(const G0, const (Y0 i))` | `(G0, Y0 i)` | `(G0, Y0 i)` |
| `ordinaryToSelectedIncoming` | `(const G0, const (Y0 (s,false)))` | `(G0, S s)` | `(G0, Y0 (s,false))` |
| `selectedIncomingToOrdinary` | `(const G0, const (Y0 (s,false)))` | `(G0, Y0 (s,false))` | `(G0, S s)` |
| `selectedMoving` | `(T forward, const (U s))` | `(T forward chordStart, U s)` | `(T forward chordFinish, U s)` |

`admissibleFamily_native_limit_unique` has independent variables for the
negative supports, positive supports, and central tracks. Therefore all these
literal presentations can be supplied directly, including the ordinary support
`S s` in each mixed incoming row. The theorem does not force both ends to use
one renamed support or alter a full chord's path.

### Both selected moving directions

Let the following be the original lower branes, using `Physical (∅,false)`:

```text
Lout := (lowerBrane G φ edge (Physical (∅,false))
           (contDiff_cylindricalTestProfile WB.H (WB.C + 1))).support
Lin  := (lowerBrane G φ edge (Physical (∅,false))
           (contDiff_cylindricalTestProfile WB.H (-WB.C - 2))).support
```

| `forward` | Negative/output support | Positive/input support | Exact stored field establishing the presentation |
|---|---|---|---|
| `true` | `T true chordStart = Lout` | `T true chordFinish = Lin` | `K.lower_negative_collar chordStart (Or.inl rfl)`; `K.lower_positive_collar chordFinish (Or.inl rfl)` |
| `false` | `T false chordStart = Lin` | `T false chordFinish = Lout` | The same original two fields, with `forward = false` |

In both cases the upper support is exactly `U s`. The two endpoint *data*
coincide with `A p s b`, but their lower supports are retained separately.
Neither the central continuation strip nor its moving track is translated.

## Nondefinitional presentations and whether a bridge is missing

**No nondefinitional family/datum bridge is needed for the current theorem.**
Each application uses the stored `K.family`, its member `c`, its exactness fields,
and the original supports above. The following distinctions are relevant only
if a later consumer changes the presentation:

1. **Mixed incoming support equality.** The equality
   `(Y (s,false)).support = edgeStage s` is the proved theorem
   `NativeSelectedContinuationFredholm.compactIncoming_support_eq`; it should not
   be described as definitional. The existing preglue predicates present both
   ends on `Y0 (s,false)`, whereas the regularity predicates keep the ordinary
   end as `mixedStageChord` on `S s`. The current uniqueness theorem supports
   both presentations directly. No equality transport or new chord choice is
   needed unless a downstream consumer explicitly changes between them.

2. **Moving track versus named brane support.** The equalities in the two-row
   direction table use the original `lower_negative_collar` and
   `lower_positive_collar` fields. Existing `track_start_eq` / `track_finish_eq`
   package these same field readbacks. The current theorem uses the literal
   track values, so it requires neither rewriting the supports nor adding
   those equalities as new hypotheses.

3. **Two namespaces for the moving-track formulas.** The selected comparison
   and `Unconditional.ContinuationData` both define `movingBoundaryClock`,
   `movingProfile`, and `movingLowerTrack`. Their displayed formulas are
   definitionally identical after unfolding. The original selected regularity
   predicate names `NativeCylindricalSelectedComparison.movingLowerTrack`
   explicitly; this report retains that exact name. The existing preglue
   predicate uses the other presentation. No new geometric bridge is needed.

4. **Final-time frame.** `Final i` is defined as
   `chordFinalFrameData (Physical i) (sphereProductForm_isSymplectic (Dart E))`.
   The compact-final row retains its own lower support `Lf i`; replacing it
   with `G0` would be incorrect. The current theorem does not make that
   replacement, and no final-frame equivalence theorem is needed.

For all compact rows, the nondegenerate-form argument is
`(sphereProductForm_isSymplectic (Dart E)).isNondegenerate`. For the moving row,
the existing `selectedMoving_levels` proof supplies the exact edge-form
symplectic proof as the product of
`GraphTrace.cylindricalTraceAmbientForm_isSymplectic` and
`sphereProductForm_isSymplectic (RemainingDart edge)`; its `.isNondegenerate`
is the required argument. The finite-dimensional model and metric-space
instances are the existing compact or edge-first ambient ones. No new weight,
regularity, energy estimate, or selected-member assumption is introduced by
the family substitution.

The convergence hypotheses remain precisely the new native convergence
predicate's hypotheses; this report does not claim that a family record alone
produces convergence, a compactification, or an index-one breaking. The current
result is uniqueness whenever the same original sequence has the stated
interior or broken readings.

## Source declarations inspected

- `JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean`:
  `PaperContinuation`, `PaperFamilyRegular`.
- `JainFirst/Unconditional/ContinuationData/Interfaces.lean`:
  `CompactContinuationFamily`, and the original moving geometry formulas.
- `JainFirst/Unconditional/ContinuationData/PerturbationCore.lean`:
  `AdmissibleContinuationFamily.data`, `.exact_negative`, `.exact_positive`.
- `JainFirst/Pairwise/NativeCylindricalSelectedComparisonInterfaces.lean`:
  `Family.family`, `.lower_negative_collar`, `.lower_positive_collar`,
  `.uniform_confinement` (literal chord and track types).
- `JainFirst/Pairwise/NativeCylindricalSelectedComparisonGeometry.lean`:
  the selected moving track and target perturbation regions.
- `JainFirst/Pairwise/NativeSelectedContinuationRegularityOrdinary.lean`,
  `NativeSelectedContinuationRegularityCompactEnds.lean`,
  `NativeSelectedContinuationRegularityIncoming.lean`,
  `NativeSelectedContinuationRegularityCompactSelected.lean`,
  `NativeSelectedContinuationRegularityMovingSelected.lean`:
  the nine original regularity predicates' full-chord and track presentations.
- `JainFirst/Pairwise/MixedStageEndWeights.lean`: `mixedStageChord`.
- `JainFirst/Pairwise/NativeCylindricalEndsSpectral.lean`:
  `nativeTraceEndFamilyChord`.
- `JainFirst/Pairwise/NativeCylindricalEndsLagrangian.lean`:
  `nativeTraceEndStageBrane`, `nativeTraceEndStageBrane_support`.
- `JainFirst/Pairwise/NativeSelectedContinuationFredholmCompactIncoming.lean`:
  `compactIncoming_support_eq`, `ordinaryChord_asCompactIncoming`.
- `JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean`:
  `originalHeightData`, `originalFinalData`.
- `JainFirst/Unconditional/CylindricalAlignedMembers/Construction.lean`:
  `retainedFamily`, `retainedData`.
- `JainFirst/Unconditional/ContinuationBreakingPreglue/Paper.lean` and
  `ClassesMoving.lean`: original preglue support presentations and both moving
  collar readbacks.
- `JainFirst/Unconditional/ContinuationChordEnds/Paper.lean`:
  `PaperLimitLevelsComplete`, `selectedMoving_levels`.
- `JainFirst/Unconditional/ContinuationLimitUniqueness/Paper.lean`:
  `admissibleFamily_native_limit_unique`, `admissibleFamily_indexOne_limit_unique`.
