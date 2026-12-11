# Fixed-K coverage from the original quantitative inputs

Source baseline: `3457495a14692575cef443df1410c23c4cba1e09`.
Reviewer: `direct_deductions`. This is a review of the complete original
`continuation-maps--breaking-coverage` contract, not a new Lean compilation
or a replacement of any analytic producer.

## Decision

**Accept retirement of `continuation-maps--breaking-coverage` as an exact
application of its original inputs.** Preserve its full every-tail
biconditional and all original analytic, class, index and proper-ray
suppliers. The only surviving direct consumer on this baseline is
`cylindrical-comparison--identify-end-complexes`.

The forward implication uses the already accepted all-nine-case quantitative
readbacks, the same fixed phase and the original same-family small-value
uniqueness. The reverse implication uses the original exact cofinal-tail
proper-ray construction and the already accepted same-correction physical
jets and total-energy limit. Neither implication assumes compactness of the
eventual collar space. The open recovered-index attachment remains essential
and is not removed by this deduction.

## 1. Strip-level convergence implies every old physical tail

Fix an original allowed breaking `b`, including its selected K member, full
outer and middle chord paths, original weight, original autonomous
representative and breaking sign. Fix the one original frame and correction
family C. Suppose the given native index-one sequence `v_n` converges to b
in the original strip-level sense. Thus it supplies the original central
and end smooth readings, signed escaping centres `a_n`, and total-energy
convergence to the sum of those same two components.

Apply the accepted negative or positive phase-normalization theorem to the
one already retained `OriginalReferencePhase`. It gives original physical
necks `R_n -> infinity`, with `R_n - |a_n| -> 0`, and eventual exact phase
zero. The central continuation map is not translated and no further
subsequence or new autonomous representative is selected. Eventual
quantifiers suffice at every following step.

The exact native contract of
`ContinuationPreglueCloseness.Paper.paperBreakingPreglueCloseness` accepts
these **original** component readings and energy convergence, together with
`R_n -> infinity` and `R_n - |a_n| -> 0`. Its conclusion is

`dist(v_n.map, U_(b,R_n)) -> 0`

in the continuous-map space of the entire compactified square. It derives
the required neck/tail control internally. In particular, the application
does not assume adjusted-centre smooth jets or infer whole-square closeness
merely from local convergence of the two components.

For all sufficiently large n, the accepted
`paperNearbyCoordinates_of_retained` and `nearby_original_contract` give a
state `y_n` in the same original weighted source and tube region with

`T_(b,R_n)(y_n) = v_n.map`,
`norm(value(y_n)) <= C * dist(v_n.map, U_(b,R_n))`.

Hence its continuous coordinate values tend uniformly to zero. This does
not assert smallness in the original weighted Sobolev norm. The accepted
`sectionMap_eq_zero_of_native`, or its all-nine `paperZeroReadback`, then
gives `F_(b,R_n)(y_n) = 0` in the original L4 target, including the actual
nonzero centre offset.

The original exact physical-phase pullback says that the normalized physical
phase of this map equals `lambda_(b,R_n)(y_n)`. Thus `y_n` belongs to the
original one-phase kernel. Apply
`ContinuationBreakingValueUniqueness.Paper.paperValueUniqueness` to the
same C, original inverse, exact phase kernel, same threshold and same
weighted norm. Its unknown-zero hypothesis requires only small continuous
coordinate values; the necessary weighted estimate is proved internally.
It follows that `y_n` is the already selected correction `x_(b,R_n)`.

Therefore `v_n = g_(b,R_n)` eventually, by equality of the literal native
maps and proof irrelevance of the native solution fields. Because
`R_n -> infinity`, for **every** old physical bound `M` above the original
collar threshold, the original sequence eventually belongs to
`{g_(b,R) | R > M}`. This is the forward implication of the full original
contract, not just coverage by one fixed tail.

## 2. Every old physical tail implies original strip-level convergence

The converse must not select arbitrary raw preimages and simply assert that
they diverge. Before the injective-ray replacement the same native map could
have more than one raw neck parameter. The original proper-ray supplier
already provides the needed exact choice control.

Use the still-required `generic-topology--proper-ray` at the original raw
native curve, with the original escape-from-unique-limits argument. Write its
injective ray as `gamma`, its old selected times as `t_m`, and its old-time
readback as `theta`. The original contract gives

`gamma((m,infinity)) = {g_(b,R) | R > t_m}`,
`gamma(r) = g_(b,theta(r))`,

with `theta(r_j) -> infinity` whenever `r_j -> infinity`. These are exact
native tail-image equalities, not a mere properness assertion.

Suppose the sequence belongs eventually to every old physical tail. In
particular it lies eventually on the injective gamma ray. Choose its unique
gamma parameter on that tail. For each integer m, membership in the old
tail beyond `t_m` and the displayed exact equality force that same unique
parameter to be greater than m eventually. Thus the gamma parameters tend
to infinity, and their original physical times under theta tend to infinity.
The arbitrary finite prefix plays no role.

The already reviewed same-C recovery, physical-equation and finite-energy
applications supply the literal native `g_(b,R)`. The accepted
`ContinuationJets.Paper.paperPhysicalJets` applies to every cofinal real-neck
sequence and gives the original central and signed end smooth readings.
`ContinuationEnergyConvergence.Consumer.paperEnergyConvergence_from_equation`
gives the original total physical energy convergence along those same times.
Together these are exactly the original strip-level convergence to b.

The original recovered-index-one producer puts the raw curve and its chosen
ray in the same native index-one fibre. The original full class addition,
original locally real native-index topology, continuity, finite face carrier
and escape/uniqueness suppliers remain unchanged wherever required by the
proper-ray and subsequent collar construction. The new ray parameter is not
identified with the old physical neck R.

## 3. Exact current sources and acceptance

The following are existing accepted sources, already bound by the active
nearby-coordinate and zero-readback actions or the historical 920f exact
conditional-application review. Current hashes were rechecked:

| Source | Used head | SHA256 |
| --- | --- | --- |
| `ContinuationPhaseNormalization/Native.lean` | `native_negative_phase_normalization`, `native_positive_phase_normalization` | `6426896c363cc9e0f0369b8c3c47f058b0cebab5aa84128ae5332319c0a378ea` |
| `ContinuationPreglueCloseness/Paper.lean` | `paperBreakingPreglueCloseness` | `72cadf8c51dbb435a735bb4af2aab1010e0697954c4dac8088981660a93f2574` |
| `ContinuationPreglueCloseness/NativeProperty.lean` | exact raw two-sign contract | `fda9543b25d4ef8d1d59a96279722ddd4d1f16d27cb3855d43d519bf2ea65575` |
| `ContinuationNearbyCoordinates/Paper.lean` | `paperNearbyCoordinates_of_retained` | `7ff272695e3438c31ebab3bc9ff1d5a193843ca38aad30221783549622794614` |
| `ContinuationNearbyCoordinates/Consumer.lean` | `nearby_original_contract` | `5dd7bc0c82dcf377ab19a73b595b91531e2fed7dc2750f3872e9783141291fc7` |
| `ContinuationBreakingZeroReadback/Generic.lean` | `sectionMap_eq_zero_of_native` | `f3495ebfc3fa6ec3eac545e40ec10420b3b36083861534fcfde57f49a78b9253` |
| `ContinuationBreakingZeroReadback/Paper.lean` | `paperZeroReadback` | `e7874a91ee92cb9253e45b32fec8586faa1d8986c2630563cbf4d192ff30b6b0` |
| `ContinuationBreakingValueUniqueness/Paper.lean` | `paperValueUniqueness` | `115c3e93523e922dbfdf237d14f5349c2dfc10d2b2ff23006b8954a84fcc644b` |
| `ContinuationJets/Paper.lean` | `paperPhysicalJets` | `c849bfec7ab50972476c90d194fc145f8dee15edb3bb1d0027176a64d134522f` |
| `ContinuationEnergyConvergence/Consumer.lean` | `paperEnergyConvergence_from_equation` | `ac9c4aaee60f51d8df40a802eafb7bc5c1325e02f36c126880469a6d5cf0a045` |

All paths in this table are under `JainFirst/Unconditional/`. This review
does not claim a newly compiled continuation-specific assembly wrapper.
It uses the original exact quantitative conclusions and elementary
eventual/tail reasoning. The generic proper-ray construction remains an
explicit Open supplier, not a newly proved theorem.

## 4. Preservation at the surviving consumer

Recursively replace the coverage row by its seven original direct suppliers,
then expand the phase-normalization application by its two original
suppliers. All surviving original ancestors must remain.

Transfer the **two entire original phase-normalization conditional clauses**
directly to `cylindrical-comparison--identify-end-complexes`, since
breaking-coverage itself is now being retired. This includes the original
native/C1 family certificate, fixed phase and full-radius inverse-chart
data, and the original selected sequence/readings with its unchanged
energy-convergence duty.

The old coverage record has no additional `conditionalOn` field and no
additional verbatim inherited-clause block in its evidence. Its assumptions
do impose exact scope and every-tail requirements. Preserve their complete
text at the surviving consumer:

> Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. This is the boundary convergence identity for the same collar space. It is proved before compactness and must hold for every collar tail, not merely one neighbourhood.

Archive the complete old record and its existing source-audit binding. Its
accepted recovery, jets, energy, uniqueness and whole-square comparison
donors remain relevant to the new consumer. No coefficient-to-collared-class
bridge or index-one recovery is supplied by this review.

The 920f reports retained coverage because they reviewed the separate
universal recovery applications and did not certify this remaining assembly.
They expressly allowed a later separate exact audit. Their concrete rejected
shortcut concerns recovered index one and the distinct relative-class
carriers; the present proof keeps that producer and does not reuse the
rejected shortcut. The 7cbd collar assembly required precisely the every-tail
biconditional proved here and continues to use the original locally real
index-one interior and full subsequential compactness suppliers.

## Independent second review

The separate `proof_reduction` reviewer accepted this deduction after checking
the complete original every-tail biconditional and the generic proper-ray
contract. It independently confirmed that `NativeProperty` consumes the
original smooth readings, the neck-error limit and total-energy convergence;
`nearby_original_contract` supplies the same region/core and continuous-value
bound; and `paperValueUniqueness` quantifies arbitrary same retained families
in all nine constructors. It also checked the unique new-ray parameter
argument against the strict old/new tail-image equalities and theta
cofinality. Its acceptance retains recovered index, full class, and both
phase clauses at `cylindrical-comparison--identify-end-complexes`.
