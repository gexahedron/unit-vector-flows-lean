# Proposed integration: the literal collared-class neighbourhood

Investigation: `/root/claims_review`, session `f62cf42020ac`.
Status: **proposed integration notes only; uncompiled; not an implementation root**.

No peer implementation was copied or changed. No source, action status, dependency arrow, audit manifest or manuscript claim is promoted by this note.

## Feasibility and current availability

The literal original collared class is locally constant at the same retained regular native witness. The radial homotopy preserves the actual moving tracks and both full chord paths. Applying the same fixed-clock collar to every member of that homotopy gives a homotopy of the literal collared squares with fixed collared labels and full end paths. Existing signed-square homotopy invariance then identifies their actual collared classes.

The inspected main snapshot was `b8a70fa9593ce6608692b0c32701b776537c02a9`. It already contains all of the native neighbourhood and radial homotopy primitives listed below. A direct read of

`JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedCollaredClass.lean`

at that main commit returned 404.

PR #168 was still open and draft at `62078c2465040950d86876bb9da27bb90f6c407e`. Its owner already provides the exact missing collar bridge in that path. This investigation therefore does not duplicate that active work. The proposed wrapper below can be integrated after coordinating the narrow bridge with that owner and validating its exact source.

## Exact existing APIs

On main:

- `ContinuationNativeClassLocalConstancy.exists_native_neighborhood_of_retained_regular_witness`, in `RegularWitnessRegion.lean`, recovers every nearby native solution as a state in the **same chart's region**, at the same family member and full ends.
- `ContinuationNativeClassLocalConstancy.exists_radial_native_homotopy` and `radial_mem_region`, in `Radial.lean`, supply joint continuity of the whole compactified map along radial states in the same weighted tube.
- `RetainedNativeChart.full_ends` fixes both whole end paths along that homotopy. Its physical side readouts, together with the end values, give the moving-track side conditions over the whole square.
- `NativeCylindricalSelectedComparison.actualCollaredSquare_eq_literalPrismFold`, in `ContinuationActualIndex/RetainedMovingKCollarPrismFold.lean`, reads the **literal unflattened collar**, not the tapered centre or cap-flattened window.
- `Floer.signedSquareClass_eq_of_fixed_end_homotopy`, in `Floer/SignedSquareHomotopy.lean`, proves equality of the signed integral classes when both labelled sides and both complete exterior paths are preserved.
- `NativeCylindricalSelectedComparison.planarGaugeMotion_lower_iff`, in `NativeSelectedContinuationSectionGauge.lean`, provides the exact selected moving-track gauge readback for either direction.

On the inspected PR #168 source:

- `ContinuationActualIndexAttachment.actualCollaredClass_eq_of_fixed_clock_homotopy` implements the literal collar transform of such a homotopy.
- `ContinuationActualIndexAttachment.actualCollaredClass_eq_of_retained_region` specializes that result to the original radial tube, comparing the original chart centre with the same represented native map.

The last theorem needs only the actual regional state, its whole-map readback and the geometric gauge boundary readback. It does not need a supplied class equation, index equation, new chart, new weight, or coefficient-class substitution.

## Proposed 21-line wrapper

Use the section variables and notation of `NativeIndex.lean`'s `ActualCollaredPair` section: `W`, `Target`, `Square`, `family`, `δ`, `a`, the true tracks and branes, full chords, `clock`, `hclock`, `L`, `U`, `hLower` and `hUpper`.

The required imports are:

```lean
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessRegion
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass
```

Open `ContinuationNativeClassLocalConstancy` and `ContinuationActualIndexAttachment` in addition to the namespaces already open in that section. The second import is **not available on the inspected main snapshot**.

The complete proposed wrapper is:

```lean
theorem exists_actualCollaredClass_neighborhood_of_regularAt
    (u : ContinuationStrip (family.data a) lower upper input output)
    (hReg : NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane
      input output (a, u.map))
    (hGauge : ∀ s y, planarGaugeMotion W (clock s) y ∈ lower s ↔
      y ∈ cobordismFixedBoundaryLower W.outgoingProfile L) :
    ∃ V : Set C(Square, Target), IsOpen V ∧ u.map ∈ V ∧
      ∀ v : ContinuationStrip (family.data a) lower upper input output, v.map ∈ V →
        actualCollaredClass W hclock u L U hLower hUpper =
          actualCollaredClass W hclock v L U hLower hUpper := by
  obtain ⟨C, x, hDom, hCore, hMap, hZero, _, _, _⟩ := hReg
  have hx := C.tube.core_subset_region hCore
  obtain ⟨V, hV, hu, hRecover⟩ :=
    exists_native_neighborhood_of_retained_regular_witness C u hx hDom hZero hMap
  refine ⟨V, hV, hu, fun v hv ↦ ?_⟩
  obtain ⟨y, hy, hY, _⟩ := hRecover v hv
  have hcu := actualCollaredClass_eq_of_retained_region W hclock C u hx hMap
    L U hLower hUpper hGauge
  have hcv := actualCollaredClass_eq_of_retained_region W hclock C v hy hY
    L U hLower hUpper hGauge
  exact hcu.symm.trans hcv
```

The same `C` and `x` from the supplied regularity witness are used throughout. The nearby solution is recovered as `y` in that same chart. Both actual collared classes are identified with the class of `C.centre`; their equality follows by transitivity. No independent chart or class is selected.

For the actual selected moving constructor, `clock = movingBoundaryClock forward`, the original track is defined by the corresponding moving profile, and the geometric `hGauge` is discharged by

```lean
fun s y ↦ planarGaugeMotion_lower_iff W forward s y L
```

after the existing exact track readback (using the buffered window where required). This is an existing geometric identity, not an added class-conservation assumption.

## Effect on the unbroken action once validated

Apply the wrapper at the original retained limit witness. Whole-square convergence enters the resulting open neighbourhood on the original sequence. Hence the exact `actualCollaredClass` becomes equal to the limit's class eventually, without a new refinement.

That is exactly the neighbourhood input of the already written `collared_retainedState_index_of_original_class_neighborhood`. Alternatively, the fibre consumer's class-refinement input can use the identity refinement after this eventual equality is proved.

This would discharge the **singleton unbroken moving class step** from the original native neighbourhood and radial homotopy. It does not duplicate the general level-class-conservation action with broken levels or actual bubble trees, and it does not prove the relative-index attachment.

Until the peer bridge is available and checked, the current moving class prerequisite stays explicit. The original geometric Maslov character must still be bound to the exact retained source and limit derivatives. No claim that this proposal compiles or completes the original action is made.
