# Same-data direct deductions reviewed on 11 December 2026

Reviewer: `direct_deductions`, independent of the graph migration and the
original Lean implementations. Source baseline: main
`3457495a14692575cef443df1410c23c4cba1e09` (607 Proved, 62 Open,
1 Conditional). This note reviews necessity in the chosen proof; it does not
claim a new compiler run or construction of an unfinished geometric producer.

## Accepted: fixed-K phase normalization

Retire `continuation-maps--breaking-phase-normalization` as an exact application
of the accepted `native_negative_phase_normalization` and
`native_positive_phase_normalization` in
`JainFirst/Unconditional/ContinuationPhaseNormalization/Native.lean`.

The original fixed `D : OriginalReferencePhase u S a0` supplies every phase
argument by projection: `D.test.cutoff`, `D.test.covector`, its smoothness,
compact and interior support, the original chart, its source and graph laws,
`D.centre_tube`, and `D.normalized`. The raw domain and scalar in the theorem
are the original `D.domain` and `D.phase` after unfolding the identity fibre
alignment. No new phase, chart, covector, frame, weight or autonomous
representative is selected.

The original supplied `SmoothReading` at the escaping centres supplies
`hEnd.values`. Its central reading at centre zero is passed through literally.
For negative centres the theorem constructs `R_n = q_n - a_n`, with
`q_n -> 0`, and the normalized map is `v_n(s-R_n,t)`. For positive centres it
constructs `R_n = a_n - q_n` and the map is `v_n(s+R_n,t)`. In both cases
`R_n -> infinity`, `R_n-|a_n| -> 0`, and positivity, domain membership and
exact phase zero hold eventually. There is no further subsequence and no
translation of the central continuation map. The action's eventual quantifier
is exactly the compiled one.

**Both entire original `conditionalOn` clauses must survive verbatim** at
their original suppliers and/or the original surviving consumer. In particular
the one already fixed physical phase is used throughout; no equality with a
separately selected `continuousRetainedPaperFrames` value is asserted. The
broken-convergence supplier still owes its original energy convergence even
though this application uses only the smooth readings. Retiring this application
does not prove breaking compactness, normalized weighted-coordinate closeness,
coverage, continuity of a root selector, or adjusted-centre smooth jets.

The accepted geometric and generic compiled-contract reviews are under
`docs/validation/continuation-phase-normalization-5e363/`. They bind nine fresh
roots, all 82 originating declarations, 32 required heads and five expanded
definition bodies to run 48483137875 attempt 1, source
`e94b1060a25f02977f00693383b10668372a151a`, with only `propext`,
`Classical.choice` and `Quot.sound`. The current `Native.lean` SHA256 is
`6426896c363cc9e0f0369b8c3c47f058b0cebab5aa84128ae5332319c0a378ea`.
The application review reuses that accepted source; it is not an additional
nine-constructor compiler acceptance.

## Accepted direct numerical applications: fixed-K index zero and one

The two candidates are `continuation-maps--index-zero-single-level` and
`continuation-maps--index-one-level-control`. Their full original prerequisites
remain required, particularly actual moving/compact index attachment, full
collared/capped class conservation, the continuation chain-index identity,
fixed-index energy and the nonconstant-bubble negative-index result. This is
not the previously rejected shortcut from coefficient labels to Maslov class.

### Same original operators and extracted levels

For the central level use its retained `NativeRegularAt` witness from
`NativeSelectedContinuationRegularityData.lean`. This retains the actual
`fderiv` at the represented state, its Fredholm certificate, its equality of
index with the retained original chart centre, and its surjectivity. Apply
`Floer.SplitProduct.regular_index_nonneg` to this exact operator. No translated
central strip or autonomous replacement is used.

For every autonomous end level use the already retained original endpoint
regularity at the same weight. The physical translation vector is a nonzero
kernel element of the same original derivative. Thus
`Floer.SplitProduct.regular_index_pos` gives a positive integral index for each
nonstationary end level. This is the same argument implemented for cylindrical
levels by `CrossBlock.levelIndex_pos_of_regular_nonstationary` and for proper
ordinary levels by `nativeSelectedStage_chart_index_pos`; the original
base-product and exact end-block attachments handle their original cases.
The chosen required problems use regular selected endpoints, as expressly
required by `continuation-analysis--end-window-passage`. Unselected seed
constructors are not added as counted problems.

The retained extraction already contains one central level and finitely many
end levels. Its contract explicitly suppresses extra stationary end levels
unless they carry concentration; these disappear once bubbling is excluded.
This suppression is part of `continuation-maps--ordered-levels`, not a new
stationary-index hypothesis or a new compactness extraction.

### Excluding bubbles before the finite sum

If the same extracted building contains a nonconstant bubble, original full
class conservation and the original chain-index identity identify its index
loss with its actual Maslov contribution. The unchanged
`continuation-homotopies--bubble-negative-index` supplies negative expected
dimension of the residual configuration for source dimensions zero and one.
The residual central operator is regular and has nonnegative index; each
autonomous level has nonnegative index, and a nonstationary one has positive
index before its translation is removed. Hence such an actual regular
remainder cannot occur. This does not infer positivity from a character or
replace a bubble by a freely chosen positive-area class. The actual bubble
extraction, its labels and the common class-conserving subsequence are kept.

With no bubbles, apply the full original class equality on that same selected
subsequence, then its original chain-index identity. The class difference is
literally zero, so its geometric Maslov evaluation vanishes. The source index
therefore equals the central index plus the finite sum of end indices. No
energy equality or no-neck theorem is used in this step.

### Index zero

Every term in this sum is nonnegative, and every remaining end term is a
positive integer. A sum of zero therefore has no end terms and the central
index is zero. This is the existing finite-sum zero criterion
`Finset.sum_eq_zero_iff_of_nonneg` (used elsewhere in this project). The
unchanged extracted central level is the only one, and there is no
concentration point.

### Index one

Apply the existing `Floer.SplitProduct.unique_active_index` to the finite
disjoint union of the central singleton and the original end-level carrier.
It returns a unique index-one term and zero indices at all other terms.
Since every retained end term is positive, either there are no end terms and
the central index is one, or there is exactly one end term, its index is one,
and the central index is zero. The original signed ordering determines whether
that end lies before or after the central level. The original endpoint
isolation attachment gives the isolated translation class of that very
index-one autonomous strip. The base-stage case needs the following explicit
argument; it must not be justified by reversing an isolated-implies-index-one
theorem.

For a base endpoint keep its original `RetainedBaseProductChoice Q`, original
packet, original positive weight and its already retained `BaseModelWeightCap`.
The accepted construction in
`NativeInteriorCharts/BaseSlice.lean:base_stage_localInterval_iff_retained_full_index_two`
first constructs a realized chart `c` about the original nonstationary strip,
with `hReal`, `h0 : 0 ∈ c.region`, `hZero : c.sectionMap 0 = 0`, and
`hq` identifying its zero quotient point with the original orbit. This entire
construction precedes, and does not assume, an index-two or nonisolation
hypothesis. Its actual derivative index equality `hi` follows from
`BaseRank.lean:baseExterior_full_index_eq_retained_product`, whose statement
has no index or nonisolation restriction. It identifies the derivative at zero
with the exact retained derivative of `Q`, using the actual completed physical
section and the original packet.

Use those same existing construction steps, then apply
`StripChart.isolated_of_full_index_one c hReal` to its zero sliced point,
with the quotient-source membership supplied by `hReal` and `h0`, and
`hi.trans hOne`. Rewriting by `hq` gives the open singleton of the original
base quotient point. The proper-stage case is the existing selected quotient
isolation theorem; the cylindrical and selected compact cases use their
accepted actual end-block index and original-quotient attachments. Thus the
base case requires neither a new topology nor a new index comparison.

The `BaseRank.lean` and `BaseSlice.lean` current SHA256 values are respectively
`0bba43e28c2eb6d86467503a2fa1897f82600bb815ecd17d2a1ceaddf6ed46c4` and
`883d2f879a7eb9129a9cdbc0bba6f6b3829c839e8e886ccc758fb27c999050d5`.
They match the actual accepted D032 source snapshot from run 48373133683,
attempt 1, in `blueprint/evidence/native-interior-charts-d032/`. The historical
acceptance was conditional only on the joint original-packet construction;
the initial-choice reduction has already discharged that guard on the current
chosen proof. The generic isolation theorem's source hash
`8baed2f1fcf683dffc50f4a68ee28f29e1904e90c45c2e50873120910b9c55bb`
matches its accepted native-coherent-local-fullness audit. Reusing the existing
chart construction and changing its final generic consequence is a direct
application, not a claim that a new base-index-one wrapper was compiled.

An earlier possible detour through a smaller uniform local isolation cap and
stationary-factor singleton isolation is deliberately not used. Although the
initial selector really accepts an arbitrary positive external cap before its
sole existential packet choice, no change to that cap is needed here.
`StationaryStripIsolation.lean` was not established by this review to have the
required accepted originating evidence, and is not an authority for this
retirement.

This proves precisely the requested two alternatives without assuming a
two-level compactification in advance. The same ordered extraction, original
full outer and intermediate chord paths, endpoints, weights and index
witnesses survive. It asserts no convergence of energy in the neck; that
remains in `continuation-maps--index-one-broken-convergence`.

The elementary generic results are already in
`JainFirst/Floer/SplitProductIndex.lean`: `regular_index_nonneg`,
`regular_index_pos`, and `unique_active_index`. That source's SHA256 is
`0ca637fe59a6a4b96c5cbbfa9df143840b8a5bd6edac4d7e1905a7ef14f616e1`.
The native witness source SHA256 is
`a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507`.
This is an exact mathematical substitution by those existing finite-sum and
same-operator facts, not a newly compiled all-paper-case wrapper.

## Accepted eventual application: H end-breaking phase normalization

The necessary conclusion of
`continuation-homotopies--end-breaking-slice-closeness` follows from the same
accepted raw-map normalization theorem, without changing its H parameter or
requiring H native-coordinate continuity. Unlike the native fixed-K wrappers,
`exists_reference_negative_necks` and `exists_reference_positive_necks` take
an arbitrary sequence `w : ℕ → C(Square, M)`. There is no common fixed
continuation-equation argument. Consequently a sequence whose terms solve
the varying equations at `τ_k` is a legitimate raw-map input.

Keep the phase, autonomous representative and orientation from the still Open
`continuation-homotopies--end-breaking-phase-slice`. Its normalized reference
phase supplies the cutoff, covector, chart, support, centre identity and
derivative normalization to the raw theorem. Keep the signed escaping
centres and original physical reading supplied by
`continuation-homotopies--parameter-convergence-topology`; its smooth reading
in particular supplies the compact reading needed for the scalar phase
argument. The output neck has the same asymptotic signed centre and makes
that fixed phase zero. The actual parameter difference
`σ_k = τ_k - τ_0` is untouched, and the complete H strip and its central
component are not translated. No quotient chart, weighted-coordinate
closeness, joint H readout continuity or root-selector continuity is inferred.

**Finite-prefix qualification.** The compiled theorem gives eventual neck
positivity, phase-domain membership and exact phase zero. It does not assert
these properties for arbitrary early sequence terms, which need not lie near
the end representative. The old H statement's unqualified wording must be
preserved verbatim in the retirement archive, while the actual application at
the surviving collar consumer must explicitly say "for all sufficiently large
k". This is removal of an unnecessary stronger finite-prefix demand in a
convergence application; it is not a proof of that stronger demand. The finite
prefix can receive arbitrary neck values without changing divergence or
asymptotic agreement, but those arbitrary values must not be claimed to solve
the phase equation. No new subsequence is taken and all eventual conclusions
remain on the original sequence.

All three original prerequisites must survive at the original consumer,
including the whole phase-construction and convergence-topology contracts.
The original H phase-construction action remains Open. The same strict
compiled authority and hash recorded for the fixed-K phase normalization
above covers these raw-map heads.

## Independent acceptance: unary local curved matrix identity

I independently read the current full
`pair-square--local-height-curvature` contract, the proposed proof in
`broad-review.md`, the native carrier and class definitions, and the older
accepted coefficient and boundary-potential sources. I agree that this row
is a direct unary boundary-count application and can be retired, provided
its ten original direct suppliers and its entire inherited original
physical-jet **and signed full-class** premise survive at `target` verbatim.
In particular, eventual exact class equality at the same common threshold
must not be replaced by energy equality or only the already supplied smooth
reading. All original disc coverage, collar class, slice, inverse and
convergence suppliers remain required.

### Same native carrier and positive-face multiplicities

Use the original `NativeRetainedUnaryGeometry.Trine.geometry F aL`, with
`pairData` literally `F.data aL` and the same global trine/equator supports.
The local compactification construction from the retained original collar
inputs has boundary the actual class fibre of the full tagged
`Floer.V2.StableEnds` at unary arity. `PSS.boundaryEven_of_compactification`
and `PSS.classCount_zero_of_boundaryEven` therefore apply to that exact class
label. Finite support is the existing finite complete face carrier, not a
truncation in class or energy, and no all-arity compactification is used.

`NativeStripConvergence.exists_isolatedFace` is surjectivity onto the entire
positive unary carrier. `FaceBuildingInjectivity.isolatedFaceBuilding_injective`
gives injectivity, since equality of the original faces implies equality of
their full buildings. Together these identify that carrier with
`Σ middle, IsolatedStrip middle output × IsolatedStrip input middle`.
Both factors contain the actual original nonstationary translation orbits,
the middle variable is the complete full chord path, and the unique unary
insertion block introduces no additional multiplicity. There is no quotient
of equal buildings or of equal coefficients.

`BrokenEndAcceptance.positiveBrokenClass_isolatedFace` gives the exact signed
class as the input-side class plus the output-side class. Applying the
original additive character gives the product of those two original weights;
commutativity puts it in matrix order, output-side weight times input-side
weight. `PSS.classCount_twoStage`, or the standard finite sigma/product sum
identities used in its proof, gives the literal matrix-square entry. This is
the full two-stage sum, including all intermediate chords and all pairs of
isolated orbits.

### Same complete stationary-disc contributions

At unary arity `StationaryBubbleAt` is definitionally the subtype of the sum
of the **whole** lower and upper marked Maslov-two evaluation fibres with
the condition `input = output`. It is empty off the diagonal. On the
diagonal proof irrelevance removes only the equality proof and leaves both
tagged complete fibres unchanged. The stationary principal strip has zero
class, and `stationaryBubbleClass` inserts each actual disc via
`PolygonClass.disc`. Thus distinct marked discs and boundary-side tags retain
their original multiplicities even when their full classes coincide.

`Trine.boundaryStructure`, its lower/upper readbacks and the selected
`F.roundBoundary aL` identify the actual structures with the original
`freezeSmooth 0` and `freezeSmooth 1`. The Maslov label is the genuine
`trineNativeBoundaryMaslov`, using the already proved actual comparison; no
numerical calibration is substituted. `nativePolygonEvaluation_disc` and
`NativeHeightTrine.boundaryBranes_evaluate` identify the original character
on every full disc class with those actual boundary-brane coefficients.
The branes share the original background via
`boundaryBackground_eq_original`, and their ambient pair map is the literal
identity. The two complete finite sums are precisely the existing
`discPotential` values, with no freely selected cap or missing-disc adapter.

For the strip coefficients, `NativeLabelEquiv` changes only support names:
its chord equivalence and strip/moduli/isolated homeomorphisms preserve the
whole map and translation orbit. `TrineLowEnergyWeights.trineModuliWeight`
is defined as the same native weight after this exact quotient map. Full
signed-class naturality follows from the older `signedSquareClass_map` and
`polygonClass_map_disc` identities, together with the original character
restriction. The two apparent local-to-native class maps have the same
ambient identity, Boolean label identity and proof-irrelevant membership
data. No injectivity of a map on coefficient classes is needed.

Finally, `nativeHeightFourChordEquiv` reindexes the complete chord carrier
by `Bool × Bool`; `nativeHeightFiniteCount` sums the whole original isolated
fibre. Its rows are outputs and columns inputs. Thus the positive-face sum
is exactly the square of the existing `nativeHeightFiniteMatrix`, and the
stationary contribution is its diagonal potential sum. Specializing the
zero class-refined boundary count gives the actual curved identity.
`selectedBoundaryPotentials_inverse_cancel` then makes this diagonal sum
zero for exactly the selected reciprocal circulation units. This derives the
`hSquare` consumed by `nativeHeightFinite_count_eq_zero`; it does not assume
that hypothesis to establish the curved identity.

### Existing compiled authority, not the unqualified helper draft

The older generic and native source identities are already accepted, rather
than merely present in the repository. Current hashes match these records:

| Source | Current SHA256 | Existing acceptance binding |
| --- | --- | --- |
| `JainFirst/PSSClassCounts.lean` | `2c16f1939844a75ea40ab724dcad43a05fb3da2d5e0f404d871d37d54c502bdb` | Accepted native-coherent-local-fullness dependency closure; full per-project compiler receipt in ordinary-coherent run 47737457994 |
| `JainFirst/Pairwise/NativeLabelEquiv.lean` | `64505790222641d29cc2577b19eee52ee9da0b19ea3b8af6b0a01d30144467fa` | Same accepted closure and per-project compiler receipt; exact compiled dependency of accepted ordinary isolated-index-one source |
| `JainFirst/Pairwise/NativeCoefficientAssembly.lean` | `821858f15e4c738b14a6353577b8908c3c8c11d0a3aa1102081c65fd8581b18f` | Accepted native-coherent-local-fullness closure and previous boundary-weight source audit |
| `JainFirst/Pairwise/TrineLowEnergyWeights.lean` | `895a3815f0446ea0ef97987cb3ea37e53cb7b6091848e756e09578b03c490829` | Same accepted closure and boundary-weight source audit |
| `JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean` | `46e284208e2c03e83986d49176cf1e5592f4061a86f17f25d3c8a5b40054867b` | `native-height-trine.json`, PASS, all five fresh roots, 86 declarations and 59 public heads, including actual selected boundary potentials |

The native-coherent-local-fullness accepted record is
`blueprint/evidence/native-coherent-local-fullness-acceptance.json`, PASS,
run 47711828853 attempt 1. The ordinary-coherent manifest and independent
accepted review are under
`blueprint/evidence/ordinary-coherent-20261206-d525/accepted/readable/`;
its PSS and NativeLabelEquiv receipt hashes are respectively
`365b62b31c3102a440b1ec911ca3f851f6e26756d75da43b8ef256c334b67fd9` and
`c1441d82ba1e57e11d1398580037750a1f817047347c06d8a58a4a3ca87ed12f`.
The separate `native-height-torus.json` PASS record verifies the whole six-disc
native fibre and exact time-one potential (six fresh roots, 170 declarations,
73 public heads). These statements are reuses of existing accepted compiler
evidence; no fresh whole-project compilation is asserted here.

The newer `NativeClassFibreBrokenAcceptance.PositiveFaceWeighted*` heads and
`TrineHeightCriticalWeight` helper are excluded as authorities, exactly as
the prior boundary-weight audit requires. No generic all-arity
`BubbleInclusiveGluing` theorem is invoked. The direct application requires
no new analytic producer or comparison between independently selected
families. It does not retire any of the ten actual geometric suppliers.

## Further candidates not credited

Both H physical-jet actions still require the real finite-product adapter
documented in `proof-reduction-980c/shared-jet-adapter-review.md`. The fixed
equation C0-to-all-jets theorem cannot be directly applied to varying H data.
The frozen parameter coordinate, reordered source plane, product Lagrangian
labels, tame vertical block and exact original physical readback must be
constructed. No adapter or compiler evidence is supplied here, so neither
action is retired on that basis.

The H physical-phase action cannot be retired solely by citing the K phase
theorem. The latter requires an exact whole-ball readout comparison for its
specific retained frame family. The canonical relative boundary shear is
identity on the phase support, but the H sigma-zero frame attachment and its
same-family readout law still need a genuine join; neck continuity alone does
not supply that law.

The K broken-convergence action includes total energy convergence. Local
component smoothness and an index budget do not imply absence of energy in
the neck. That part remains explicit and is not removed by the preceding
numeric reductions.
