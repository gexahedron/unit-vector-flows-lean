# Independent source review: continuation preglue closeness

Reviewer: `/root/frontier`, 10 December 2026. Claim: #217,
`continuation-maps--breaking-preglue-closeness`.

## Review scope and status

This is a source-level mathematical and interface review of the eight
non-self-authored implementation modules listed below. It does not assert
compiler acceptance, exhaustive axiom acceptance, or acceptance of a hosted
artifact. Those checks must refer to the exact final source and actual build
outputs separately. The reviewer authored the confinement and final property
wrappers; those modules require the other reviewer's independent assessment.

The eight modules pass this source-level review. Their statements and proofs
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
| `OriginalConvergence.lean` | Each theorem unpacks the existing signed convergence predicate exactly once, retains its same nonstationary `u` and same `a`, and returns the original quotient identity, divergence, readings and energy clauses together with full-distance closeness for every supplied original chart and normalized neck. Both signs apply the corresponding universal native property directly. |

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

The intermediate compiler identified an ill-typed universe generalization in
`Windows.compactReading_uniform_slices`. Its slice-helper binder now reads
`M : Type`, matching the existing original `CompactReading` predicate and all
native/paper manifold types. This does not add a mathematical hypothesis or
change any actual consumer. The separate generic metric comparison remains
universe-polymorphic. The correction was independently re-read and the exact
source binding below was refreshed; final strict execution remains pending.

The completed three-helper diagnostic identified two linter messages at the
same `Readings.lean:96:65` combinator. The reviewed repair changes only the
final ` <;> ring` to `; ring` in the translation identity proof. The preceding
product-coordinate simplification, identity, hypotheses and all statements
are unchanged. The exact source binding below now includes this compiler-
directed tactic-sequencing correction; final acceptance still requires the
complete fresh contribution and its independent evidence review.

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

The final `OriginalConvergence.lean` adapters were also inspected. They follow
this rule literally: the `u, a` returned by each theorem are exactly those
unpacked from its input predicate, and the complete original certificate is
returned alongside the added universal conclusion. No quotient-uniqueness,
representative-reidentification, new phase or new preglue selection is used.

## Paper coverage and bounded node-status recommendation

This structural assessment also records how the final wrappers connect to
the original action. Those wrappers were authored by this reviewer, so this
paragraph does not replace the other reviewer's independent review of them.

`PaperBreakingPreglueCloseness` explicitly matches all nine constructors:
ordinary, compact physical, compact final, ordinary-to-incoming,
incoming-to-ordinary, selected compact, ordinary-to-selected-incoming,
selected-incoming-to-ordinary, and selected moving. Every branch quantifies
every member of its stored family. It uses that same family and the same
original lower and upper labels. The ordinary branch does not exclude the
empty stage. The selected moving branch retains its original direction and
moving track, and its native conclusion covers both breaking signs. The
corresponding proof uses the exhaustive constructor split and the
confinement theorem for the same stored member in each branch.

The original action's four prerequisites have the following roles:

| Original prerequisite | Exact input or role in the closeness theorem |
| --- | --- |
| `continuation-maps--breaking-phase-normalization` | The supplied `R`, its divergence, and the literal error `R - |a| → 0`. The theorem applies to every such supplied `R`, so it also applies to the actual phase-normalized necks without selecting new ones. Phase vanishing is not needed for this stronger comparison statement. |
| `continuation-maps--breaking-preglue` | The fixed original chord-flow coordinates, central component and autonomous representative, together with the actual eventual preglue certificate. The theorem is universal over such supplied coordinates and therefore specializes to the previously retained coordinates without reconstructing them. |
| `continuation-maps--index-one-broken-convergence` | The signed original center sequence, original closed-strip smooth readings, and original energy sum. The two `OriginalConvergence` adapters consume the existing signed convergence predicates and retain their witnesses once. |
| `continuation-analysis--end-jets` | The original endpoint regularity is already part of the upstream original solution/chart development. This proof introduces no additional quantitative end-jet or uniform tail premise; its full-map endpoint limits follow from the supplied compactified strip maps and complete endpoint faces. |

Correction after inspecting the current `blueprint/build.py` schema:
`validate_action_inputs` requires every direct prerequisite to be proved
before an action can have status `proved`. It requires a conditional action
to name its unfinished direct inputs explicitly. The earlier recommendation
to mark this action proved while its original inputs remain open was wrong
for this schema.

After the separate required executable and original-artifact checks succeed,
the correct status is **Conditional** while phase normalization and index-one
broken convergence remain unfinished. The original statement and all four
original prerequisite edges must remain unchanged. The two `conditionalOn`
entries should identify these original constructions, with their actual
mathematical outputs and witness linkage, rather than inventing a new
confinement or comparison premise.

The broken-convergence input must supply the actual convergent sequence or
subsequence, its same central component and autonomous representative, full
matching and outer chords, signed escaping centers, both original smooth
readings and the original physical-energy sum. Phase normalization must use
that exact convergence packet and unchanged representative, retain its fixed
physical phase, and supply the actual `R_n → ∞` with `R_n - |a_n| → 0` and
the original phase-vanishing output. The present theorem uses the same
`R_n`, chart and preglue; its metric conclusion does not need to use phase
vanishing. The `OriginalConvergence` adapters unpack the convergence witness
once and never infer convergence to a different fixed representative from
quotient equality alone.

The complete whole-square implication under those original antecedents has
therefore been supplied at source level, but its application in the chosen
full proof still awaits those original input constructions and executable
acceptance. This is not a claim that the full Jain proof is unconditional.
No node status or prerequisite was changed by this review.

## Bounded read-only consumer-fit check

The original nearby-coordinate consumer fits the produced metric statement
directly. `NearbyCoordinates` in `ContinuationNearbyCoordinates/Main.lean`
and `nearby_original_contract` in `ContinuationNearbyCoordinates/Consumer.lean` take the
literal hypothesis `dist v.map (preglue R) < η` in the metric of continuous
maps on `ChordInterval × ChordInterval`. The negative and positive frame
families in `ContinuationBreakingFrames/Interfaces.lean` have the exact preglue
parameters `negativeBreakingPreglue C centre u` and
`positiveBreakingPreglue C centre u`, respectively. The coordinate theorem
therefore receives the same chart, components and neck used in the present
conclusion, with no transfer of chart or map required.

That consumer returns an original weighted-source state in the same tube
region and core, exact compactified-map recovery, and a bound on its
continuous values by `C * dist v.map (preglue R)`, with positive `η, C` and a
neck threshold chosen before the nearby strip and neck. It does not demand
a C1 estimate or smallness of the weighted Sobolev norm. The original
`breaking-slice-closeness` node also asks for small continuous values, not a
small weighted norm. Given a tolerance `ε > 0`, the proved distance limit
supplies eventually `d_n < min(η, ε / C)`, and divergence of the same `R_n`
supplies the coordinate threshold and any prescribed neck bound. The
separate retained-phase and native-zero readback inputs still supply the
slice condition and equation-zero condition. No consumer interface mismatch
was found, and no downstream action or implementation was claimed or changed.

## Compiler-directed name and assembly corrections

The completed current-source compiler run identified a name-resolution error
in the two `OriginalConvergence` quotient clauses. Explicitly naming
`JainFirst.NativeInterface.V2.stripPoint` selects the canonical native
translation-quotient map used by the original signed convergence predicates.
The original definition in `Floer/StripTopologyCore.lean` and both original
convergence clauses were independently re-read. This qualification changes no
representative, hypothesis, conclusion or proof term; it repairs the intended
name's resolution. The source binding below includes both explicit qualifications;
all other source bytes are unchanged.

The companion `Paper.lean` edit only qualifies the ambiguous `Pairwise` open
as `_root_.JainFirst.Pairwise`. Its source SHA-256 is
`72cadf8c51dbb435a735bb4af2aab1010e0697954c4dac8088981660a93f2574`.
This is a supplementary binding for a self-authored wrapper, not an independent
review of that wrapper's proof. The other reviewer separately covers this
namespace edit and the two `apply`-to-`refine` assembly corrections in the
compact/moving producers, whose constituent proofs and original data are unchanged.
All such corrections still require the complete fresh executable gate.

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
| `Readings.lean` | `40288e8ead6666436d91df4a56d5ef9bb230a323d799bec307fd2e5f1e2961f5` |
| `NormalizedControl.lean` | `0d9641902dcb058821a9469d8b3b0c440144aa91a677c512e25ec2cd8fc33552` |
| `Windows.lean` | `d90989ccc30c8fddcf414e75b3307afaeaea1e330966555a39a7b84c834e3135` |
| `PreglueValues.lean` | `85e340a863d9b8596113fd2e22b36997060e80719d0e9ea5976f0e6ed9e84c51` |
| `NativeComparison.lean` | `490296ebde80751331974ae8216831fc2216e8499f14fb0b5af0e964d753fd16` |
| `OriginalConvergence.lean` | `d4a548cb825de34eaf129108646be851a10e693cee6e8bba0b0d41cc6c168926` |
