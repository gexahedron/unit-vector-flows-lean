# Homotopy end-breaking preglue: original dependency review

## Scope and review boundary

This reviews the four original prerequisite arrows and the actual family attachment of
`continuation-homotopies--end-breaking-preglue` at baseline
`12c328d9fde7d002071c04dbacc8672493899ad8`.
The mathematical sources were reviewed locally at
`7f6a2464e98ac2779ec8ea7c9306290abe5dca33`, after integration with main
`d855dd8be64e623de20c7cb925f95946f21bb452`, and published as proof reference
`90e364f43d938edcbd035589af703c1e8cdfa237`. The local and published commits have
exactly the same complete Git tree, `a6bd89899bd3e4356e16e2d85ef212299d10c829`;
this tree equality was independently checked against local Git and GitHub Git data.
Both original family-source hashes listed below were checked again at the local
reference and are unchanged by this same-tree publication.
The original statement, selected witnesses, native maps, full chord paths and both
attaching ends remain the contract. This is source-level mathematical review, not a
compiler receipt or completed evidence-receiver acceptance. The reviewer authored
Generic.lean and independently inspected the Main adapter and original action graph;
the separate coordination reviewer reviewed Generic.lean independently.

The reviewed Generic source is SHA256
`3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488`.
The repaired Main source is SHA256
`4ec011e6be44a8e67c1cdcd329fe98f2b464e768d60627fe80bfea063b15e786`.
Its compiler-driven local changes only repair clock theorem visibility and one notation
quotation; they change no declaration statement, hypothesis, coordinate or map.

## The four original arrows

| Original prerequisite | Mathematical use for this constructor | Review recommendation |
| --- | --- | --- |
| `continuation-analysis--parameter-data` | Identifies the actual retained family and its literal tracks; supplies exact autonomous coefficient tails. | Retain. It is already Proved at the baseline and latest inspected main. The target's older evidence string calling it Open is stale. |
| `continuation-analysis--parameter-regularity` | Chooses the later common regular relative parameter and supplies index/transversality properties used in correction and counting. None is needed to construct the geometric preglue. | Remove only this immediate arrow. Keep the global regularity action Open and keep its arrows to consumers that require regularity. |
| `cylindrical-test-curves--all-strip-regularity` | Retained cylindrical witness and endpoint-coordinate lineage. The adapter retains the exact `retainedData hQ W p s b`; its common-chord coordinate derives from `paperEnd hQ`, zero Hamiltonian and the original comparison collar. | Retain conservatively. No regular member or endpoint is reselected. |
| `continuation-analysis--end-jets` | Weighted decay estimates are unnecessary for existence/smoothness of this geometric splice. Native closed-strip smoothness and compactified continuity suffice to enter the chart uniformly. | The immediate arrow is mathematically redundant. Preserve the already-Proved end-jets action and its quantitative consumers, particularly the following residual-error action. |

The reason for the second recommendation is a strictly stronger constructive theorem:
the adapter proves the property for every relative parameter `c`, every nonnegative
fixed homotopy neck `T`, and every matched native continuation/autonomous pair. In
particular, it applies to the same eventual `c*`, positive `T`, index minus-one
continuation solution, and fixed index-one autonomous representative in the original
action. It does not choose `c*`, prove its existence, change the family, or assume a
pregluing conclusion. Its generic existence theorems derive the smoothness and
chart-membership hypotheses used by the at-length constructors.

This distinction does not make the entire homotopy argument unconditional. Regular
selection, finite configuration families, state-plus-neck correction, error bounds and
native gluing coverage retain their separate obligations.

## Exact family and identity attachment

The already accepted baseline
`blueprint/evidence/open-obligation-reduction-20261210/mathematical-reconstruction.md`
identifies the moving homotopy as precisely
`translatedData Kplus Kminus bplus bminus T c`, with the original selected parameters
shifted by the explicitly vanishing relative scale. The Main adapter uses exactly that
expression and the literal `lowerTrack`, with a fixed original upper brane.

Both imported sources match the accepted `source-bindings.json` byte hashes:

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean` | `4d5a1c0101b8fa5848c64ca3eb8174686c685a45600561273f96b72e18027f51` |
| `JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean` | `77be5f90b5cfef990542add5043b7142ef7446819c181d56698d531f780b367c` |

The existing `translatedData_zero` states equality with the literal
`ContinuationData.ofStripData A` at zero neck for every relative parameter.
The existing `lowerTrack_zero` identifies the boundary track there with the constant
original starting brane. Consequently no additional identity-family adapter is missing.
This does not assert a finite comparison-map face: the accepted family contract has
the literal identity at zero and the same two selected comparisons at the broken end.

## Construction and remaining scope

For a fixed original homotopy neck `T`, the negative and positive tails begin at
`-T` and `T + 1`. The two generic existence theorems choose a threshold at least
`2*T + 4`, further enlarged until the original component tails lie in the same
common-chord chart. They use `tendsto_straight_atTop`,
`tendsto_straight_atBot` and `eventually_spliceGood`; no quantitative weighted jet
estimate is assumed. The literal original negative and positive maps translate only
the autonomous component by the original gluing length, and the original complete
at-length certificates establish all boundaries, complete ends, smoothness and
off-splice identities.

The same coordinate at the original starting brane is used at both ends of the round
trip. The construction covers every proper stage, including the empty stage, and both
comparison directions. It is a property of the supplied configurations, so it neither
requires nor claims a nonempty or finite configuration family. Its threshold may
depend on that configuration, as in the original per-configuration preglue statement.

Varying the homotopy parameter near the fixed configuration, restoring a
boundary-compatible coordinate tube, obtaining a uniformly small residual, and solving
the coupled state-plus-homotopy-parameter equation remain the adjacent actions. They
are not silently asserted by this geometric result.
