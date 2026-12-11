# Review of the exact proof substitutions

Baseline: `3457495a14692575cef443df1410c23c4cba1e09`, with 607 Proved,
62 Open and one Conditional action. This review concerns independent work
remaining in the chosen proof. It makes no new Lean compilation claim.

## The numerical continuation arguments

The ordered extraction, original full-class conservation, actual state-index
attachment, chain-index formula, fixed-index energy and bubble exclusion are
retained. In particular, the coefficient character is never substituted for
the geometric collared or capped class. Once those original inputs are supplied,
the central actual regular derivative has nonnegative index. Each retained
nonstationary autonomous level has a nonzero translation vector in the kernel
of its own regular derivative, hence positive integer index. The original
extraction omits redundant stationary end levels once concentration is absent.

After the original bubble-exclusion argument, full class conservation and the
chain-index identity give the source index as the sum of those same indices.
A sum of zero excludes every nonstationary end. A sum of one, by the already
proved `Floer.SplitProduct.unique_active_index`, has one active term. Thus it
is either the central index-one level or one original index-one end attached
to the central index-zero level. This uses the same subsequence, signs, complete
chord paths, weight and actual operators. It does not supply energy convergence
on the separating neck.

The index-one action also requires isolation of its actual endpoint orbit.
That requirement cannot be dropped. Proper-stage and cylindrical endpoint
isolation retain their existing original-chart applications. For the base,
`NativeInteriorCharts/BaseRank.lean` identifies the index of the actual
completed physical section with that of the original retained product chart.
The construction in `NativeInteriorCharts/BaseSlice.lean`, up to its local
variables `c`, `hReal`, `h0`, `hZero`, `hq` and `hi`, constructs the realized
translation quotient chart and identifies its full derivative before using
any index-two hypothesis. Apply `StripChart.isolated_of_full_index_one` to
this same zero using `hi` and the supplied index one; its source law and `h0`
give source membership, and `hq` gives the original quotient point.

This is an application of an existing chart construction, not a claim that
the exported index-two theorem states an index-one conclusion. The chart
construction and the generic isolation theorem are in the accepted native
interior-chart source closure. No extra local-isolation cap, different packet,
new weight or independently selected endpoint is needed. The alternative
small-cap/product-singleton route was considered and rejected as unnecessary.

## The two phase-normalization applications

For fixed K, the already accepted negative/positive normalization theorems
take precisely the retained `OriginalReferencePhase` and the original smooth
end and central readings. Both complete original Conditional hypotheses are
copied verbatim to the surviving coverage consumer. Their original producers
remain prerequisites. In particular, the physical phase is fixed once from
the original family's certificate; a separately selected frame family is
not substituted, and the total-energy obligation of broken convergence
survives even though normalization uses only value convergence.

For H, the raw theorems `exists_reference_negative_necks` and
`exists_reference_positive_necks` accept a sequence `w : ℕ → C(Square, M)`.
They do not require these maps to solve one fixed continuation equation.
The unchanged phase-slice construction supplies the fixed smooth normalized
phase, and the unchanged convergence topology supplies the signed centres and
compact window reading. Thus the same application permits varying `tau_k`.
It changes neither the central continuation map nor
`sigma_k = tau_k - tau_0`.

The theorem gives phase zero and phase-domain membership **eventually**.
The old H action's wording did not qualify the finite prefix. That stronger
requirement is unnecessary: its sole direct consumer is a limit of supremum
distances, and subsequent coordinates and coverage use sufficiently late
terms. This reduction retains the tail conclusion and does not claim that
an arbitrary early map admits a zero of the prescribed phase. The entire old
statement is archived. The phase construction itself and the whole-strip
closeness estimate remain Open.

## The local curved matrix identity

Only the selected local trine datum `S = F.data aL` is used. The existing
local classwise compactification application retains its ten original
suppliers. The full physical-jet and separately supplied signed-class premise
inherited from the earlier raw-convergence reduction is copied verbatim to
`target`; smooth convergence and finite energy do not imply that class law.

On each original class fibre, `PSS.boundaryEven_of_compactification` and
`classCount_zero_of_boundaryEven` give zero class-refined boundary count.
The full finite positive boundary is in bijection with
`Sigma middle, IsolatedStrip middle output × IsolatedStrip input middle`:
`exists_isolatedFace` gives surjectivity and
`isolatedFaceBuilding_injective` gives injectivity. The unique unary insertion
does not add a multiplicity. `positiveBrokenClass_isolatedFace` reads the
signed class as the sum of the same two component classes. Applying the
original character and `classCount_twoStage` therefore gives the corresponding
entry of the original matrix square, with rows outputs and columns inputs.

The other boundary summand is literally the endpoint-equality subtype of
the lower and upper complete marked Maslov-two evaluation fibres. Unequal
full chords give an empty carrier; equal chords retain both side tags and
every marked disc. The original `nativePolygonEvaluation_disc` and
`boundaryBranes_evaluate` identify their weights with the actual boundary
potentials. The native label equivalences retain physical maps and quotient
points, and `nativeHeightFourChordEquiv` exhausts the full chord set. These
are identities of complete counts, with no truncation or quotient that would
change multiplicities.

The resulting boundary equation is the curved square identity. At the
already specified inverse incident circulation units,
`selectedBoundaryPotentials_inverse_cancel` supplies the exact `hSquare`
consumed by `nativeHeightFinite_count_eq_zero`. The target's old statement
that `hSquare` comes from a still-Open local-curvature application is replaced
by this derivation. No new square-zero premise is introduced. All-arity
`BubbleInclusiveGluing` is neither supplied nor used.

## Why other promising candidates remain

The external review checks current theorem signatures, versions and adapter
costs. The external Jain declaration assumes the conjecture. The apparent
Floer existence, local Lagrangian-neighborhood, fixed-equation neck and
abstract Maslov results do not construct the required original weighted
moving-boundary objects. No unverified external import is credited.

The moving-cylinder fixed-index energy deduction is valid once its actual
index attachment is supplied. The entire active energy action also includes
compact families with nonconstant end chords. Located compact physical-area
readbacks require constant ends; the nonconstant-end geometric area-difference
bridge remains necessary. The full action is retained.

The H physical-jet statements need the actual varying-equation adapter,
including the closed strip boundaries and all spatial derivative orders.
The fixed-equation theorem is not a direct substitute. The H physical-phase
construction needs the original frame and inverse-chart attachment and is
also retained. Fixed-K broken convergence includes total energy and remains
Open after the finite index argument.

## Mechanical preservation conditions

`migrate.py` pins the integration parent and the unchanged builder and Lean
gates. It expands each removed application into its original suppliers,
preserves every survivor's statement, assumptions, status, witnesses,
conditional clauses and files, and checks equality of every transitive
prerequisite set after deleting only the retired applications. It archives
the full old records and transfers both conditional clauses and the inherited
prose premise literally. The only prose replacements remove obsolete claims
that the now-derived local square is still a separate Open premise.

No action is added, merged into another action or promoted to Proved.
All surviving node, panel and area coordinates are unchanged. Revised arrows
use the existing router, and the unchanged builder verifies the resulting
graph and source audit. The rebuilt manuscript and its complete active
mathematical reading references are checked separately from Lean acceptance.
