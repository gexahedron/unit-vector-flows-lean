# Four homotopy equation readbacks are generic consequences

Review base: `74df9e63a064544001f77276fa7ed9d31d4d10c4`.
The reviewed graph has 722 actions: 614 Formalized, 96 Open and 12 Conditional.
This report concerns four existing Open actions only. It does not construct
any homotopy frame, correction, smooth recovery or inverse, and it does not
claim a new Lean compilation. The reductions use generic theorems already
present on this exact base.

## Proposed retirements

| Existing Open action | Required producer retained at its consumer |
| --- | --- |
| `continuation-homotopies--composition-converse-equation` | `continuation-homotopies--composition-uniform-frames` |
| `continuation-homotopies--end-breaking-converse-equation` | `continuation-homotopies--end-breaking-uniform-frames` |
| `continuation-homotopies--composition-physical-equation` | `continuation-homotopies--composition-smooth-recovery` |
| `continuation-homotopies--end-breaking-physical-equation` | `continuation-homotopies--end-breaking-smooth-recovery` |

The converse consumers are the corresponding coverage actions. The forward
consumers are the corresponding finite-energy actions. Replace the retired
prerequisite by the displayed original prerequisite, preserving all other
inputs, statuses, statements, hypotheses and witnesses. The frame producers
already belong to the ancestors of both smooth-recovery actions; their exact
restored physical readbacks remain required.

The mathematical reduction is four duplicate equation attachments removed,
with no replacement action. The original source, target, offset, positive
weight, source coordinates, full chords, tracks and selected relative
parameter remain unchanged. Current-main integration must count any
concurrent contributions separately.

## 1. The original frame contracts already include the essential identity

For composition, the original uniform-frames action requires the restored
completed equation of the literal `H_tau` at its literal preglue, with the
physical residual of that preglue as its offset. It also explicitly requires
the original weighted-residual convention, the actual weight multiplier and
target measure, and proof of every source/target transport used. It is not a
promise merely to construct an arbitrary smooth map with a similar name.

For end breaking, the original uniform-frames action requires a single map
on `X_(e,R) × (-eta_e,eta_e)` with physical readback equal to the residual
of `H_(tau_0+sigma)` on the literal `T_(e,R,sigma)(x)`. Its fixed-source
boundary trivialization, original weighted convention and every norm
transport are already part of that unchanged action. This stronger exact
readback is the reason no separate equation attachment is needed later.

The generic representation is `ContinuationBreakingFrames.FramedSectionAt`.
Its construction `framedSectionAt_of_restored` in `Restored.lean` derives
the physical identity and its smooth-core clause from the native principal
and zeroth coefficients, the fixed smooth physical readout and the original
offset. In particular it does not assume that the preglue solves the equation.
The offset is generally nonzero.

In original coordinates the identity on smooth states is

```
F(x)(s,t) = exp(delta * abs(s)) * frame_x(s,t)(CR_H(T(x))(s,t))
```

almost everywhere for the original open-strip measure. If the original
frame construction expresses its target through a specified linear
equivalence, apply that equivalence to both sides first. Its injectivity
and preservation of zero are sufficient. This deduction uses no estimate
on its operator norm and does not change or recenter the weight.

## 2. Native maps imply completed zeros: both converse actions

The exact existing theorem is

```
JainFirst.Unconditional.ContinuationBreakingZeroReadback.
  sectionMap_eq_zero_of_native
```

in `ContinuationBreakingZeroReadback/Generic.lean`. It quantifies over an
arbitrary continuation datum `K`, arbitrary centre, arbitrary original weight
and every `FramedSectionAt K ... centre`. It assumes only a state in that
same tube's coordinate region and equality of its literal map with the map
of a native `ContinuationStrip K` with the same tracks and full ends. The
conclusion is equality to zero in the same `StripLp 4` target. It makes no
breaking-pair, exact time cutoff, bounded-neck, zero-centre, regularity,
index or inverse assumption.

The proof uses `W.core_of_native`, then
`physical_residual_of_restored`, then the native strip equation and
`Lp.ext`. The readback rederives the identity from `W.section_eq`,
`principal_native`, `zeroth_native` and `offset_ae`; it does not drop the
centre residual. The wider theorem `sectionMap_eq_zero_of_smooth_ae` uses
only smoothness of the same physical map and almost-everywhere vanishing
of its native residual, so no finite-energy construction is needed for
the core readback itself. If physical-map equality is stated only on the
closed strip, the same accepted module supplies
`map_eq_of_stripMap_eqOn`, using density in the original compactified
square, followed by `sectionMap_eq_zero_of_native_eqOn`.

For composition, instantiate `K := H_tau` at the supplied `b,tau` and its
retained preglue frame. For end breaking, fix the supplied `e,R,sigma`
first, instantiate `K := H_(tau_0+sigma)` at the corresponding original
tube, and use the fixed-source identification already owed by the frame
producer. The original state maps to its own tube coordinate; it is not
replaced by a newly selected state or by a solution-centred chart. Pulling
the zero equation back through the original target equivalence gives
`F_(e,R)(y,sigma)=0`.

Fixing `sigma` here does not eliminate its occurrence in the physical tube
or the datum: both retain precisely that value. No derivative with respect
to `sigma` is taken and no assumption about smooth dependence on `sigma`
is added. The interval, neck threshold and entire original parameter range
are preserved pointwise.

## 3. Completed smooth zeros imply the pointwise equation: both forward actions

There is an existing generic classical-equation theorem that includes a
nonzero centre offset:

```
JainFirst.NativeInterface.V2.SpatialStripTube.
  spatialOffsetSection_zero_classicalEquation_of_contDiffOn
```

in `SpatialSpliceInteriorRealization.lean`. Its type is generic in the
smooth coefficient functions `G` and `F`, bounded background, original
spatial tube and weighted completion. It does **not** have a `PairData`
or longitudinally independent equation hypothesis. The `PairData` variable
is introduced only after this theorem in that file. Consequently its use
does not substitute an ordinary autonomous equation for `H_tau`.

For an original regional correction state `x`, smooth recovery gives
closed-strip smoothness of its literal physical map. The original smooth
inverse tube readout, via
`continuation_value_smooth_of_physicalSmooth`, gives smoothness of that
same coordinate-value function `xi`. Restrict it to the open strip and
to differentiability order one. No weighted norm bound or new extension
of `xi` is needed. The restored-zero equation differs from the theorem's
`spatialOffsetSection` only by the order of its two summands; use
`add_comm` with the original offset.

For the chain-rule application below, apply the existing
`mem_core_of_fullBoundedValue_contDiffOn` with the original nonnegative
weight, regional state and this full closed-strip coordinate smoothness.
It gives core membership of the **same** state. Its `core_realized`
representative and raw derivative agree with the original coordinate
readout; `value_smooth` identifies the values, and the original raw-jet
identity supplies the derivatives. This supplies every smooth-core
hypothesis of `frame_continuationResidual_eq_coefficients` without
assuming native-strip membership or selecting another correction.

The cited theorem gives, at every point of the open strip,

```
partial_s xi + G(background,xi)(partial_t xi) + F(background,xi) = 0.
```

Its proof explicitly upgrades the original weak equation using
`coordinateWeakDerivative_ae_fderiv` and
`Measure.eqOn_open_of_ae_eq`; hence it establishes pointwise equality,
not just equality of almost-everywhere representatives.

Now use the existing exact chain-rule identity
`SpatialStripTube.frame_continuationResidual_eq_coefficients` for that
same datum, tube, state and smooth coordinate representative. The
`principal_native` and `zeroth_native` equations from the original frame
producer turn its right-hand side into the displayed zero. On the open
strip, `fderivWithin` on the closed strip equals `fderiv`, as already used
in the existing `spatialSection_zero_stripResidual_of_contDiffOn` proof.
Injectivity of the original fibre frame gives

```
continuationNativeResidual H (T(x)) z = 0
```

at every original open-strip point. This is definitionally the equation
clause in `ContinuationStrip`. No finite energy, native-strip record,
regularity, gluing theorem, second correction or replacement PDE is an
input. Finite energy remains the unchanged downstream Open action.

For end breaking, perform this argument at the correction's actual
`sigma_(e,R)`, with physical map `T_(e,R,sigma_(e,R))(x_(e,R))` and datum
`H_(tau_0+sigma_(e,R))`. The source and target transports are those already
fixed in the original frame family. The constant `sigma` in this pointwise
argument is still present in every coefficient and in the tube; its moving
boundary is not frozen to `sigma=0`. For composition use the actual `tau`.

Thus the two original physical-equation statements are direct applications
of the same checked generic coefficient theorem and chain-rule identity.
They do not require the pending independent continuation physical-equation
PR #146, which retains its original action and ownership.

## 4. Source identity and acceptance boundary

| Source on the review base | SHA-256 |
| --- | --- |
| `JainFirst/Floer/V4/PairExistence/SpatialSpliceInteriorRealization.lean` | `a15588b2bea90bc49d67efbba14d6ccc5f5b3b35c7a787fe0d296a8a03a4e812` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Restored.lean` | `19df4ecf4166be8ee4665e7de7d646772e1d966a239697529016a0ab71826d05` |
| `JainFirst/Unconditional/ContinuationBreakingZeroReadback/Generic.lean` | `f3495ebfc3fa6ec3eac545e40ec10420b3b36083861534fcfde57f49a78b9253` |
| `JainFirst/Pairwise/NativeSelectedContinuationZeroChartsReconstruction.lean` | `6216f8598cfb42da442cc57cc5338c591b8197823282fa5de267767a4a2c2d7a` |
| `JainFirst/Floer/V4/PairExistence/SpatialStripClassicalEquation.lean` | `b98641f0106628dc52cff30d8b215640b96a731926027e3179069fc2525e6187` |

`restored-stage-recovery.json` includes the original successful strict
receipt for `SpatialSpliceInteriorRealization`, and
`native-coherent-local-fullness-acceptance.json` binds its current hash
exactly in the accepted project source closure. The generic reverse
theorem is the accepted mathematical source of the Formalized
`continuation-maps--breaking-native-zero-readback` action; its independent
source/contract review is `continuation-zero-readback-referee.md`.
That review explicitly checks the original offset, arbitrary retained
frame, native-map equality and zero in the original L4 target.

These are historical source and acceptance bindings, not a fresh local
build or an assertion that the still Open homotopy frames have been
constructed. The remaining analytic obligations keep their exact original
contracts. No statement is strengthened to absorb a missing construction.

## 5. Independent review

The independent external-reuse reviewer checked both converse deductions
against the complete generic theorem and original frame records, including
the nonzero offset and the fixed-`sigma` transport. The separate
original-contract reviewer independently accepted the forward deductions
after checking the generic coefficient theorem's absence of an autonomous
`PairData` hypothesis, the actual pointwise conclusion, and preservation
of the correction's own value of `sigma`. Its requested explicit
smooth-coordinate-to-core bridge has been added in section 3. Both reviews
retain the exact original frame construction as an Open producer; neither
substitutes a guessed frame record for it.
