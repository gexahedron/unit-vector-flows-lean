# Independent source review: continuation preglue closeness

Reviewer: `/root/frontier`, 10 December 2026. Claim: #217,
`continuation-maps--breaking-preglue-closeness`.

## Review scope and status

This is a source-level mathematical and interface review of the seven
non-self-authored implementation modules listed below. It does not assert
compiler acceptance, exhaustive axiom acceptance, or acceptance of a hosted
artifact. Those checks must refer to the exact final source and actual build
outputs separately. The reviewer authored the confinement and final property
wrappers; those modules require the other reviewer's independent assessment.

The seven modules pass this source-level review. Their statements and proofs
retain the original sequence, central continuation component, autonomous
component, complete chord maps and supplied neck sequence. No mathematical
mismatch with the claimed original action was identified in this scope.

## Original action

The active node asks for uniform comparison on the entire compactified square
between the original converging sequence and the same retained continuation
preglue, at the necks supplied by the separately owned physical phase
normalization. Its original strip-level convergence supplies the central and
escaping smooth component readings and the sum of their original physical
energies. Local convergence alone would not prove the action: both complete
outer tails and the joining interval must also be controlled.

The reviewed implementation obtains that missing control from the original
energy sum. It never uses the desired full-square comparison or a no-neck
estimate as an additional geometric hypothesis. Its generic native comparison
theorems take the separately proved confinement property; the final paper
producer discharges that property for the original compact and moving
families. The confinement producer itself is covered by the other reviewer's
independent source review.

## Module-by-module review

| Module | Reviewed mathematical and interface content |
| --- | --- |
| `EnergyExhaustion.lean` | `densityExhaustion_residualWindowMass` packs the original test window, central rectangle and translated endpoint rectangle once their three centers separate. Fatou supplies eventual lower bounds on the two retained component masses. Rectangle exhaustion and convergence of the original total energy then force the residual mass to zero. The test window is any compact subset of the closed strip. No subsequence or replacement energy is introduced. |
| `NativeResidual.lean` | The two component integrals are identified with the literal continuation and autonomous energies using the existing closed-strip/open-strip integral identity. The negative and positive smooth-reading adapters invoke the original first-jet/density theorems on the exact endpoint rays. The central reading is still centered at zero, and the endpoint reading still uses the original `a`. |
| `Readings.lean` | A change of reading center tending to zero preserves local uniform convergence to the same map. The larger compact rectangle covers the shifted points; continuity of the compactified strip-shift map controls only the fixed limiting map. The sign adapters derive `a + R → 0` or `a - R → 0` from the exact upstream `R - |a| → 0`. They do not reconstruct a phase or transfer smooth jets. |
| `NormalizedControl.lean` | The original three-region controls transfer to the signed normalized necks by enlarging the fixed cutoff by one. The old cutoff `C - 1` provides interval containment; `C + 1` provides separation. Both unbounded tails and the entire middle interval keep their original full chords. No new divergence hypothesis is needed. |
| `Windows.lean` | `twoLevel_comparison` covers the full left exterior, full right exterior and midpoint window. It combines compact component readings with all three complementary controls and the four correct component endpoint limits. `compactReading_uniform_slices` upgrades the original reading to the metric on full transverse continuous maps, using the compact transverse interval. |
| `PreglueValues.lean` | The chart splice remains inside the same retained chord-flow chart and approaches its full matching chord. The original `NegativeBreakingPreglueAtLength` or `PositiveBreakingPreglueAtLength` certificate supplies the literal middle formula, both exact exterior formulas and both compactified end faces. The final assembly checks all points of the compactified square, including the two infinite faces. The argument does not assume fixed boundary tracks. |
| `NativeComparison.lean` | Both signs combine the normalized readings, normalized confinement, whole-exterior comparison and same-chart middle estimate. Negative component centers are `(-R, 0)` with midpoint `-R/2`; positive centers are `(0, R)` with midpoint `R/2`. The autonomous component is not reselected or translated. Pointwise estimates give the full continuous-map metric bound, hence the asserted sup-distance tends to zero. |

## Bounds and coverage

The energy proof uses two lower approximations to component rectangle masses,
one approximation of their sum by total component energy, and one upper
approximation of the sequence energy. Four errors of size `ε / 4` suffice.
The actual window mass is nonnegative, so the resulting upper estimate is
exactly the metric convergence statement to zero.

For geometric comparison, each point belongs to an exterior region or the
closed midpoint window. Exact endpoint faces are handled separately by the
original preglue certificate. The native comparison uses pointwise error
less than `ε / 2`, obtained from its `ε / 4` component and middle estimates;
the continuous-map distance is therefore at most `ε / 2`, which is strictly
less than `ε`. This avoids exchanging an infinite supremum with a strict
pointwise bound of the same size.

The types used by the reviewed statements match the intended metric objects:
slice comparisons occur in `C(ChordInterval, M)`, while the final comparison
occurs in `C(ChordInterval × ChordInterval, M)`. The middle chord is its complete
continuous path, not a single endpoint value. The chart splice assumptions
refer to the supplied original coordinate chart and original component maps.
The `ProperSpace` chart-model hypothesis is suitable for the retained
finite-dimensional chart models.

## Existing convergence predicates

`ContinuationLimitUniqueness.NegativeConverges` and `PositiveConverges` each
contain one nonstationary autonomous representative `u`, one center sequence
`a`, its quotient identity, the appropriate signed divergence of `a`, both
original smooth readings and the original energy sum. After unpacking that
certificate once, these are exactly the component inputs consumed here.

The active action already retains the representative used by the preglue and
phase. Consequently, no new analytic theorem is required merely to change
from the raw original convergence fields to the named predicate. A useful
explicit adapter may return the same `u, a`, preserve the quotient identity
and all convergence clauses, and add closeness for every supplied chart and
neck satisfying the original normalization and preglue certificate. It must
not infer convergence to a different fixed representative from quotient
equality alone. Such an adapter does not duplicate phase production.

## Remaining acceptance work

Fresh strict compilation, exhaustive originating-declaration and recursive
axiom checks, and independent review of the exact resulting build evidence
remain separate requirements. No blueprint status promotion follows from
this source review alone. If a reviewed source changes mathematically, its
source review must be updated before acceptance.

## Reviewed source bindings

| Source | SHA-256 |
| --- | --- |
| `EnergyExhaustion.lean` | `35b17c458894fa4d11199407641135925b6480d9f40a4f8ebc3fa4f5816996e4` |
| `NativeResidual.lean` | `5824edfa9a457a653f6a5de7cda52da39f24a762e242a3c1450b928d16b01197` |
| `Readings.lean` | `d0c17b56cd3385af44f84d280f8de182607d19576fe13b5f7cad09abb5d0e2b2` |
| `NormalizedControl.lean` | `0d9641902dcb058821a9469d8b3b0c440144aa91a677c512e25ec2cd8fc33552` |
| `Windows.lean` | `6ea3882ef2ac6d69dfc25af47db4a3832a8fbeda1e256f2b2b0713c0b633351e` |
| `PreglueValues.lean` | `85e340a863d9b8596113fd2e22b36997060e80719d0e9ea5976f0e6ed9e84c51` |
| `NativeComparison.lean` | `490296ebde80751331974ae8216831fc2216e8499f14fb0b5af0e964d753fd16` |
