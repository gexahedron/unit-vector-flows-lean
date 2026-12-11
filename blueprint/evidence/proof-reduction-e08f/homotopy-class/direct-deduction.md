# The original signed classes of all three homotopy recovery faces

Baseline: `3539678ad67262604df5af7835d8866d10b3833f`.
Candidate action: `capped-weights--continuation-parameter-class-addition`.
This is a mathematical deduction on the original raw recovery maps, submitted
for independent review. It is not a new Lean compilation or acceptance of any
remaining frame, inverse, compactification, index or extraction construction.

## 1. Exact conclusion and unchanged inputs

For every required selected relative family, keep its original graph, proper
stage (including the empty stage), direction, selected member, relative
parameter, positive weight, complete endpoint paths and installed integral
coefficient labels. Keep the actual recovery families, including their chosen
correction states and the actual parameter at an interior end breaking. We
prove the original signed `PolygonClass` equality at the identity, composition
and both interior end-breaking faces. No character is evaluated in this proof.

In particular, this coefficient class is not the smaller graph-labelled
geometric class used for Maslov indices. No implication from coefficient-class
equality to geometric index is asserted. The existing actual-index and both
chain-index actions keep their complete original scopes.

The original action's full statement, assumptions, evidence and prerequisites
are preserved in `original-contract.json`. Its suppliers remain prerequisites
of its consumers after inlining. The original source construction of each raw
recovery remains conditional on its unchanged frame, inverse and correction
suppliers. The argument below proves the class consequence once those same
objects exist; it does not add a class hypothesis to their construction.

## 2. A compact reference square suffices in the noncompact target

Let `B` be the literal sewing of two original component squares with the same
full matching chord. Its image is compact, because the closed source square is
compact. For the actual moving target, use the existing retractions of the
installed coefficient labels from
`ContinuationLevelClass/MovingCoefficientRetracts.lean`.
Their nonemptiness witnesses come from the original output chord. The lower
label is the whole planar factor times the same moved compact lower support;
the upper label is the original trace times the same remaining-stage support.
Both labels are closed. The ambient target is a finite-dimensional locally
compact metric manifold. No compactness of the entire target is required.

Apply
`SquareNeighborhoodRetracts.exists_pos_fixed_end_homotopy_near_compact`
in `ContinuationLevelClass/CompactReferenceSquareHomotopy.lean`, with reference
image `range B`. It provides a positive tolerance such that every sufficiently
close labelled square is homotopic to `B` through the same two labels, fixing
every full column on which the maps agree. The comparison square need not be
independently confined: that theorem constructs a larger compact neighborhood
from local compactness. This is the hypothesis missing from a naive use of the
older compact-target readout theorem.

Consequently, suppose the original preglues `U_R` admit, for every tolerance,
eventual continuous longitudinal maps `q_R : [0,1] -> [0,1]`, with
`q_R(0)=0`, `q_R(1)=1`, for which `U_R o (q_R,id)` is uniformly close to `B`.
The original full endpoint paths are equal on both vertical columns. The
near-compact theorem and `signedSquareClass_eq_of_fixed_end_homotopy` therefore
give equality of their signed integral classes. The already proved
`signedSquareClass_length_reparam` identifies the class of `U_R o (q_R,id)`
with that of `U_R`. Finally `ContinuationStrip.sewClass_eq_add` evaluates the
literal sewing as the signed sum of the two original classes.

The maps `q_R` are used only inside this topological class calculation. They
do not change a physical recovery, its analytic equation, its gluing length,
its selected component representatives, or its phase. Monotonicity is not an
extra premise: the stated class-invariance theorem needs only continuity and
the two fixed endpoints.

## 3. The required longitudinal comparisons are elementary value estimates

The metric theorem
`exists_squareLengthReparam_close_of_two_level_controls` in
`Floer/StripBreakClock.lean` takes arbitrary compactified component paths.
It requires five value controls: the two exterior readings, the middle neck
near the full common chord, and the two component tails near that chord. Its
proof is independent of the PDE, energy, relative classes and translation
symmetry of a component.

For each fixed pair, first choose a large compact source window in both
component coordinates. Uniform closeness of their remaining tails to the
full common chord follows directly from continuity of their compactified
maps. Then choose a sufficiently large physical neck. On the two exterior
pieces the literal preglue equals the corresponding shifted component
exactly. Between the two retained component windows, the same tails are close
to the common chord. On the finite splice band, the physical chord-flow
formula is close to that same complete path by
`ContinuationPreglueCloseness/PreglueValues.lean`,
`eventually_flowedSplice_close_chord`. This theorem allows arbitrary
compactified component maps and retains the actual original chord chart.
These are precisely all five hypotheses of the metric theorem.

For composition, the original readings are at centres `-tau` and `+tau`,
and the splice is centred at zero. Use the actual two translation maps in
the metric theorem. The common chord is constant in the moving comparison,
because its endpoint Hamiltonian is zero; the argument also works with the
entire nonconstant path in a compact comparison. For an interior end breaking,
the readings are at `(-R,0)` or `(0,+R)`, with the original splice at `-R/2`
or `+R/2`. The already proved
`HomotopyEndBreakingPreglue.paperHomotopyEndBreakingPreglues` gives both
original exterior identities and the same original full-chord splice. The
negative and positive compact clock proofs spell out this application; their
five scalar estimates use only these maps and identities. The generic metric
theorem, rather than a fixed-boundary type cast, is used for the moving case.

All thresholds are chosen after the tolerance and before the variable neck.
There are finitely many original configurations in each required problem,
so taking a finite maximum makes the eventual class conclusion common to the
complete original carrier. No uniformity over all graphs is claimed.

## 4. Composition: the same correction has the same class as its preglue

At each sufficiently large original `tau`, let `S_tau` be the retained spatial
tube and `x_tau` the same selected correction. The path of states `r*x_tau`
lies in that tube's original regional ball. The exact theorem
`signedSquareClass_eq_of_regional_native_readout` in
`ContinuationNativeClassLocalConstancy/Class.lean` gives a homotopy from
`S_tau.map 0 = U_tau` to `S_tau.map x_tau = g_tau`. Its hypotheses are the
original tube's boundary and complete-end readouts, and membership of the
original correction in its original region. The actual lower track at this
fixed `tau` lies in the installed lower coefficient label; the upper track
is the original upper label. Every full endpoint column is fixed by the
tube readout, for every intermediate state.

Hence `[g_tau]=[U_tau]` as signed integral classes, before any equation is
required of an intermediate map. Section 2--3 gives
`[U_tau]=[u_1]+[u_2]` in the same orientation as literal sewing. The actual
readback `retainedH_originalClass` and `retainedK_originalClass` in
`ContinuationMovingCoefficientLabels/OriginalContract.lean` identifies these
signed squares with exactly the installed classes used by the consumer.
These readbacks keep every physical map and every complete chord unchanged.

## 5. Interior end breaking: keep the actual sigma, and remove its shear

The original unconstructed uniform-frame producer already fixes its tube to

```
T_{R,sigma} = relativeMovingTube W forward S_R tau0 (tau0+sigma),
S_R.map 0 = U_R.
```

This choice predates this reduction and is part of the current original
producer evidence. We do not replace an arbitrary supplied tube. The retained
recovery is `g_R = T_{R,sigma_R}.map x_R` at its actual `tau0+sigma_R`.
The regional radial homotopy at this fixed actual `sigma_R` proves

```
[g_R] = [T_{R,sigma_R}.map 0].
```

By `relativeMovingTube_map` the latter map is exactly
`sectionGaugePhysicalMap W forward tau0 (tau0+sigma_R) U_R`.
Set `theta(q)=sectionGaugeClock forward tau0 (tau0+sigma_R) q`. Use the
explicit homotopy

```
(r,q) |-> planarGaugeMotion W (r*theta(q)) (U_R q),  0 <= r <= 1.
```

This is jointly continuous because the fixed-parameter clock is continuous
on the complete square and the original planar shear is jointly smooth.
No assertion of joint compactified continuity in a varying neck is needed.
The shear changes only the planar imaginary coordinate and leaves all sphere
coordinates pointwise unchanged. It therefore preserves the installed lower
coefficient label, whose planar coordinate is unrestricted. On the upper
edge and on both complete chord columns the clock is identically zero by
`sectionGaugeClock_upper`, `sectionGaugeClock_chordStart` and
`sectionGaugeClock_chordFinish`. Those edges and columns are fixed pointwise.
Thus `signedSquareClass_eq_of_fixed_end_homotopy` proves

```
[T_{R,sigma_R}.map 0] = [U_R].
```

This equality is valid at each allowed actual parameter, not only in a limit.
It does not rely on an unproved bound for the variable preglue images or on
energy convergence. The homotopy is a homotopy of coefficient-labelled
squares; it need not solve an intermediate equation or preserve one fixed
analytic moving track. It does preserve precisely the installed labels
required by the class quotient. The original parameter, state, phase and
recovery are untouched.

Sections 2--3 now identify `[U_R]` with the signed sum of the same original
`H_tau0` component and its autonomous endpoint component, with the original
negative/positive order. In the compact fixed-boundary version the shear is
absent and the radial homotopy already gives `[g_R]=[U_R]`. Thus no compact
comparison obligation is silently replaced by a moving-only source type.

## 6. Identity face

The accepted identity-face count identifies the complete original index-zero
fibre at `tau=0` with the stationary strip (and makes it empty for unequal
ends). It does not by itself construct a nearby parameterized solution branch.
That local construction uses the still-required original parameter-section
and native chart suppliers. At the stationary strip the state derivative is
onto by the original ordinary regularity and has index zero by the accepted
identity-face index comparison; hence it is invertible. Apply the implicit
function theorem to the jointly smooth original parameterized section with
the selected relative parameter held fixed. This is the original local
identity recovery, with the original complete endpoint paths. Local
uniqueness identifies any already retained identity recovery made by this
construction with that same branch; no independent correction is selected.

Here physical-map continuity follows directly in this one fixed native chart.
The branch states tend to zero in its original positive-weight `W^{1,4}`
source. The continuous representative estimate and the fixed smooth tube
readout give uniform convergence on the compactified square. In the moving
case use the original relative tube based at `tau=0`. Its boundary shear is
the identity outside one common compact source window for small `tau`; on
that window its smooth clock difference tends uniformly to zero. The actual
planar profile difference is bounded, so the shear displacement tends
uniformly to zero as well. Both entire chord columns are fixed exactly. This
is the elementary zero-order version of the already recorded relative-tube
comparison, without a family of changing weighted sources.

Apply the same near-compact homotopy theorem with the original stationary
square as reference and the same installed labels. The class of every
sufficiently small positive-parameter recovery is the class of the original
stationary solution. Alternatively, in the specified relative tube the
radial-state homotopy followed by the explicit coefficient-preserving shear
homotopy in Section 5 gives the class equality directly. There is no
long-neck argument at this face. The original parameterized section,
regularity, native chart, uniqueness and complete-fibre identification stay
as suppliers; none is inferred from an integral coefficient or from the
identity count alone.

## 7. Dependency and accounting consequences

Inline the preceding proof at each original consumer, replacing this action
by all of its original prerequisites. Preserve the accepted identity-face
supplier and the same existing coefficient-label and class-local-constancy
sources explicitly in the review. Any additional already-proved prerequisite
edge needed to make those dependencies visible must be recorded, together
with the exact ancestor delta. All original Open suppliers remain Open.

This eliminates one independent class-addition action. It introduces no
new analytical assumption, no new independent action and no status promotion.
The implementation work is direct substitution of the existing generic
metric, homotopy, reparametrization and sewing theorems, plus the displayed
pointwise shear homotopy. This evidence does not claim that a specialized
all-family Lean wrapper has been freshly compiled.

In particular, neither extracted-limit class conservation nor extracted-limit
energy conservation is used to prove class addition on the raw recoveries.
Those difficult constructions remain at their original scope. The same is
true of original geometric index attachment, disc normalization, uniform
moving inverses, parameterized sections and strict identification of the
original end operators.
