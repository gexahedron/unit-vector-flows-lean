# Original homotopy maps: continuity from their retained readout

## Decision and scope

The two actions `continuation-homotopies--composition-native-continuity` and
`continuation-homotopies--end-breaking-native-continuity` admit a direct
deduction from their original continuous frames, source gauges and coherent
corrections. The deduction must record the common-readout construction below
when choosing the still-open uniform-frame witnesses. It does **not** apply to
an arbitrary independently chosen tube at every neck. In particular, bounded
first jets at zero do not imply continuity of nonlinear tubes away from zero.

This review supports retiring these two independent proof tasks after that
construction choice is recorded. It does not claim that a new Lean declaration
for either full homotopy family has been compiled. The homotopy frame, inverse,
remainder and equation-continuity producers remain open with their original
contracts. No new analytic estimate, alternate source norm or native-map
continuity premise is added to a supplier.

## Make the tube choice before the correction family

The original uniform-frame actions are constructive existential statements.
They have not supplied a tube that must now be replaced. Choose their
fixed-boundary compact tube by

`JainFirst/Unconditional/ContinuationEquationContinuity/FramesNaturality.lean`
`exists_uniformCompactNativeTube_natural`.

Its quantifier order matters. From the compact set of actual centre/frame
features and the original compact sets of boundary positions, it chooses **one
positive radius and one smooth readout before every centre and frame map**.
For every admitted centre and its actual frame it then produces
`CobordismFixedBoundaryCompactTube` with exactly that radius and that readout.
It also retains `FullFibreReadoutNatural`: the readout depends on the frame and
coordinate only through their actual ambient displacement. Its
`change_frame` theorem is an equality on the whole fibre, not a comparison of
derivatives at zero.

For the moving lower track, use the original planar shear to straighten it,
apply this construction with its original fixed lower and upper embeddings,
and undo that same shear. The compact feature set, original spliced transports
and uniform derivative estimates are still those required by the uniform-frame
action. The planar clock remains bounded, so the existing compact geometric
feature range is retained. The physical shear is smooth in its clock and
target variables; `NativeSelectedContinuationSectionReadout.lean` exposes
`contDiff_planarGaugeAmbientMotion`, `planarGaugeAmbientMotion_inclusion` and
`continuationPhysicalReadout_eq_tube`. Thus adjoining the clock as a finite
feature yields one smooth physical readout of the very same tube. All these
choices precede selection of the coherent correction family `C`.

At end breaking the already recorded choice is even more specific:

```
T_(e,R,sigma) = relativeMovingTube W forward S_R tau0 (tau0 + sigma).
```

Here `S_R` is the original sigma-zero tube with the above common readout. Retain
`0 < eta <= min(1/2, tau0/2)`. The definitions and theorems in
`NativeRelativeContinuationSectionMovingTube.lean` retain, literally, the
original completion, trace planes, value reader, radius, core and region.
`relativeMovingTube_map` identifies the complete compactified map with the
original parameter-relative shear of `S_R.map`. Its inverse frame is the
actual chain rule. Neither a correction nor a solution-centred chart is
reselected.

This construction does not discard the nonzero preglue residual. The original
restored equations still use the original datum and coefficients, plus the
actual weighted centre residual. In particular,
`NativeRelativeContinuationSectionMovingCoefficients.lean` has
`moving_coefficients_of_retained_readout` for an **arbitrary** completed tube
with the retained finite readout; it does not assume the centre solves the
equation. Its principal and zeroth coefficients read the literal
`translatedData` residual in the literal `relativeMovingTube`.
`ContinuationBreakingFrames/Restored.lean:restoredSection_physical` restores
the offset and gives the exact factor `exp(delta * abs(s))` in the original
target realization. The existing uniform-frame task must still supply all its
bounds, domains, offsets and boundary identifications; this choice introduces
no zero-centre assumption and completes none of those outstanding estimates.

## The geometric deduction is independent of the equation datum

Fix one configuration and one finite base neck `a`, and use its already
retained original weighted source gauges. Write `y_r` for the same selected
correction carried back to the source at `a`. The coherent-correction argument
gives continuity of `y_r`; at end breaking it gives continuity of the product
`(y_R, sigma_R)`. There is no need to choose inverses continuously.

There are three exact, equation-independent steps from these source
coordinates to the complete compactified map.

1. **The actual coordinate values are continuous in the bounded-function
   norm.**
   `ContinuationEquationContinuity/EquationGaugeReaders.lean` proves
   `sourceGaugeValueReader_eq` for every original `SpatialStripTube` at the
   new parameter and `continuous_actualSourceGaugeValues` for any such family.
   The reader is the original reader composed with the actual weighted gauge;
   it is not a new unweighted or recentered norm. Applying this continuous
   operator family to `y_r` gives continuous original coordinate values.

2. **The same values are continuous on the entire compactified square.**
   `ContinuationEquationContinuity/NativeTube.lean` proves the generic
   `dist_compactValues_le_dist_fullValues` for two arbitrary spatial tubes
   over possibly different genuine boundary trace spaces. It bounds the
   uniform distance of compactified coordinate maps by the bounded-function
   distance of their original full value readers. Its proof uses density of
   the finite strip and includes both complete chord faces. Thus no separate
   endpoint convergence or tail estimate for the corrected states is needed.

3. **The actual physical readout preserves that continuity.**
   If `f_r(q)` is the retained feature consisting of source time, embedded
   straightened preglue, actual transport matrix, and the original shear
   clock, then the tube construction gives the exact identity

   ```
   incl (g_r(q)) = Readout(f_r(q), compactValues_r(x_r)(q)).
   ```

   The common `Readout` is smooth. The original
   `*-neck-continuous-frames` action already requires uniform convergence of
   the preglue maps and transport matrices on the whole closed strip. Their
   compactified versions converge uniformly as well: the supremum distance
   bound extends from the dense finite strip to the square. The actual clock
   is jointly continuous as explained below. Therefore the right-hand side
   is jointly continuous in `(r,q)`. Since `incl` is an embedding, the same
   is true of the literal physical map. The compact-square exponential law
   (`ContinuousMap.continuous_of_continuous_uncurry`) gives continuity into
   `C(Square,M)`, hence continuity in the uniform topology on maps of the
   compactified square. Uniform continuity on the entire unbounded neck ray
   is neither required nor asserted.

The last argument is exactly the proof of
`NativeTube.lean:continuous_familyNativeMap`, using its generic coordinate
distance lemma and ordinary continuous-map evaluation. That exported theorem
is packaged for `FramedSectionAt` with fixed datum `K` and fixed coefficient
record `A`. That packaging cannot be applied verbatim to the varying
homotopy datum. The proof itself uses no equation, Hamiltonian, coefficient
realization, Fredholm index or fixed-datum identity. The equation-independent
objects just listed supply every term of the same proof. This distinction
prevents attributing a nonexistent moving-`K` theorem to the fixed-`K`
declaration, while avoiding a spurious new analytic obligation.

The fully generic endpoint is already exported as
`ContinuationNativeContinuity/Interfaces.lean`
`continuous_nativeMap_of_sourceCoordinates`. The three steps above discharge
its `RegionalReadoutContinuous` premise for the chosen original tubes on the
whole regional source, independently of any selected correction.

## Joint continuity of the actual shear at the compactified ends

Pointwise smooth dependence on the neck alone would not prove the required
joint continuity. The original clock provides more.

`NativeRelativeContinuationSectionMovingClock.lean` gives
`contDiffOn_sectionGaugeClock_spatial` on the finite closed strip, together
with `sectionGaugeClock_local_tails`. Near each finite neck there are **common
physical tails** on which the relative clock is exactly zero for every
nearby parameter. On the compactified square these are neighbourhoods of
the complete end faces. Joint continuity therefore follows from the smooth
finite-strip formula in the interior and the identical value on those common
end neighbourhoods. The same argument applies to the actual composition
clock using `moving_compactClock_local_tails`; continuity is local in a finite
neck, so unboundedness of the entire neck ray poses no problem.

For end breaking the exact finite-feature version is also available in
`NativeRelativeContinuationSectionMovingReadout.lean`:

- `sectionGaugeClock_at_boundedLength` retains the actual relative clock
  after replacing the source coordinate by the existing bounded clock with
  bound `abs(tau0) + 2`;
- `contDiff_relativePhysicalReadout` is joint smoothness in the actual
  parameter, retained finite feature and state coordinate;
- `relativePhysicalReadout_eq_tube` identifies it with the original
  `relativeMovingTube` at every displaced state of the original ball;
- `domain_relativePhysicalReadout_eq` retains the whole original finite
  coefficient domain.

No assertion about a separately continuous arbitrary family is used. The
physical motion is the identity on the complete upper edge and both complete
chord faces. On the original translated autonomous phase-test support it is
also the identity by the already permitted common-tail threshold. Thus the
same phase functional, chosen representative and original source gauges
remain in use.

## Apply to the two requested conclusions

For composition, set `r = tau`, use the same selected correction `x_(b,tau)`
and its original source gauges. The three geometric steps give continuity of
the literal `g_(b,tau)` on exactly the coherent family's retained ray. There
is no translation quotient and no nonzero phase functional.

For end breaking, apply the steps first to the sigma-zero map
`S_R.map(x_(e,R))`. The same gauged zero in the product source gives continuous
`sigma_(e,R)` by the coordinate projection, because the prescribed gauges act
as the identity on that coordinate. The exact equality
`relativeMovingTube_map` then gives

```
g_(e,R)(q) = sectionGaugeMotion W forward tau0
              (tau0 + sigma_(e,R)) q (S_R.map(x_(e,R))(q)).
```

Its joint continuity proves continuity into `C(Square,M)`. Adding the
continuous first component `tau0 + sigma_(e,R)` proves the requested
continuity of the **pair**, including the actual corrected homotopy parameter.

The chosen constants, ray, zeros, inverses, phases, original weight, full
chords and native maps are unchanged. Uniform-frame construction and its
continuous feature estimates remain required for the exact same witnesses.
This deduction proves neither higher-jet convergence nor compactification
coverage and grants no credit for those separate actions.

## Accounting condition for the parent review

Record the common-readout witness choice in the existing open uniform-frame
actions, before `C` is chosen. Then the two native-continuity conclusions are
derived consequences of already required producers and the exact geometric
readout construction. Do not count this as an unconditional Lean closure, as
a continuity theorem for arbitrary tube selections, or as permission to
replace a previously selected correction family.

## Accepted-source provenance checked on 11 December 2026

The companion [source bindings](native-continuity-source-bindings.json) records
the current and accepted SHA256 of eleven cited source files, their Git blob
identities and the corresponding existing acceptance records. Every comparison
passed. This is a new source-identity check against existing compiler evidence;
it is not a new Lean build or binary replay.

- `FramesNaturality`, `NativeTube` and `EquationGaugeReaders` are owned roots
  of the accepted equation-continuity run **48302958398**, at proof head
  `ce64be11f681e2d7f4a14d503af8c8fc723df174`. Their current SHA256 values match
  both the accepted source closure and the prepared-integration owned-source
  hashes. The check additionally rehashed **all 3,144 project sources** in
  that accepted closure and found no missing or changed file. This closure
  also authenticates the unchanged `UniformTube`,
  `CobordismFixedBoundaryCompactTube`, selected moving physical readout and
  generic `Restored` prerequisites. The original acceptance records 57 fresh
  strict roots and the recursive axiom union `propext`, `Classical.choice`,
  `Quot.sound`.
- `NativeRelativeContinuationSectionMovingClock` and `MovingTube` match
  the exact accepted owned-source hashes and strict receipt hashes of run
  **47873926158**, proof head
  `2ad2a777af0aaeeb1fd7e1e43c51de2a3f9faa6a`. The existing
  `relative-continuation-sections/integration.json` records acceptance and
  source/dependency identity at integration. It explicitly does not close
  the entire relative-section action, and neither does this reuse.
- `NativeRelativeContinuationSectionMovingReadout` matches accepted run
  **47910094937**, proof head
  `07c2d8a488c250651245b54e13851938d886dcd3`. Its preserved strict receipt was
  rehashed against the accepted receipt digest; the exact source digest
  matches both before and after the original successful compiler run. The
  receipt reports exit zero, warnings as errors, stable inputs and all six
  output artifacts. The accepted recursive axiom union is the same three
  standard axioms.
- `ContinuationNativeContinuity/Interfaces.lean` matches the accepted
  conditional supporting library recorded in
  `complete-source-audit.json#continuationNativeContinuity440d`, from run
  **48491437790**, proof head
  `d1f2f34a1bda808ded2f31bf1017f7e442c1800c`. Its source SHA256 and Git blob
  both match that existing record. The original acceptance blob and digest
  are copied into the binding file. Its conditional status is retained:
  the generic theorem is reusable, while the original source-coordinate
  and universal-readout premises still have to be supplied by the deduction
  above.

The supplementary `moving_coefficients_of_retained_readout` citation explains
the canonical nonsolution-centre construction already recorded by the preceding
`proof-reduction-980c` review. It is not a new proof dependency for the geometric
continuity implication and is not promoted here to a newly accepted homotopy
section constructor. The original H uniform-frame producer still owns that
restored equation and every one of its original estimates.
