# Two further continuation consequences after the nine-action reduction

## Scope and result

This is a read-only mathematical review against commit `ae82658f0ab95d0c5e68f2b638720e9759d4b026`, tree `9443b8414394bed789ce8ee05c210161eba2dfc6`: 762 active actions, 615 proved, 137 Open, and 10 conditional. It does not alter that committed nine-action reduction or claim that either additional retirement has already been integrated.

Two remaining Open actions are direct consequences of their existing, unchanged prerequisites. Each can be removed without adding an analytic statement, changing a selected witness, strengthening an upstream contract, or promoting an unfinished producer. Together, a read-only substitution test gives 760 actions, 615 proved, 135 Open, and 10 conditional; all actions remain reachable from `target`, with no missing prerequisite or cycle. These counts describe the proposed two-action substitution only.

| Proposed retirement | Current direct consumers | Replacement prerequisites |
| --- | --- | --- |
| `continuation-maps--zero-dimensional-compactness` | `continuation-maps--finite-counts` | Its original three prerequisites: `continuation-analysis--endpoint-compactness`, `continuation-maps--index-zero-single-level`, `continuation-maps--unbroken-limit-convergence` |
| `continuation-maps--breaking-native-continuity` | `continuation-maps--breaking-local-fullness`; `continuation-maps--breaking-collar` | Its original three prerequisites: `continuation-maps--breaking-coherent-corrections`, `continuation-maps--breaking-equation-continuity`, `continuation-maps--breaking-smooth-recovery` |

The proposed substitutions retain every original prerequisite. In particular, the first does not remove endpoint compactness merely because some of its work is also visible in the extraction theorem. No finite-counts, inverse-function, index-isolation, collar, or coverage retirement is asserted in this review.

## 1. Sequential compactness of the full index-zero K fibre

### Exact original conclusion

`continuation-maps--zero-dimensional-compactness` says:

> Every sequence in a full index-zero native continuation fibre of the same selected K has a convergent subsequence in that original fibre.

Its assumptions retain the actual selected K, full fixed chords, moving or fixed boundary tracks, original Fredholm index and retained weight. They prohibit an energy cutoff and an autonomous-strip translation quotient. The action's own evidence says it assembles the same-subsequence extraction, bubble/class accounting, index-zero exclusion, and native unbroken convergence.

### The existing premises already give the full conclusion

Fix one of the required selected continuation problems, its complete outer chords x and y, and any sequence in its entire index-zero fibre.

1. `continuation-maps--fixed-index-energy`, already upstream of `index-zero-single-level`, supplies one finite energy bound for the full fixed-index fibre. This is not a restriction to a chosen energy sublevel.
2. The proved `continuation-maps--ordered-levels` supplies a strict subsequence and its central level at shift zero, together with the possible escaping levels and concentration sets. Its statement and assumptions require one retained selection; there is no new choice of K, chord, shift convention, or endpoint operator.
3. `continuation-maps--index-zero-single-level` states precisely that the ordered levels of this index-zero sequence, at that energy bound, consist of the central level alone and have no concentration point. All bubble exclusion and index accounting remain in that existing Open producer.
4. Apply `continuation-maps--unbroken-limit-convergence` with k = 0 to the same retained extraction. Its exact conclusion is that the subsequence converges uniformly on the compactified square to a native K-strip from x to y of index k. Thus the limit is an actual point of the original index-zero fibre.

The unbroken-convergence producer expressly retains the hard endpoint work: uniform convergence at both ends, no escaping mass, and identification of the limit index. The proposed retirement neither derives those facts from local convergence nor moves them into an untracked adapter.

### Native topology: no missing attachment

There is no stronger, independently chosen topology in the retired conclusion. The source
`JainFirst/Unconditional/ContinuationClassLocalConstancy/Topology.lean`
defines
`JainFirst.Unconditional.ContinuationClassLocalConstancy.nativeTopology`
(line 50) as the topology induced by the literal map

`u ↦ u.map : ContinuationStrip D lower upper input output → C(Square, M)`.

The same file explicitly discusses restriction to every native subfibre with its original subspace topology. This definition keeps the original datum, tracks, complete chord paths, and map; it introduces no quotient or replacement strip. The accepted same-chart result
`JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.exists_continuation_nativeZero_homeomorph_of_sameChart`
in `NativeSelectedContinuationZeroChartsSelectedHomeomorph.lean` uses exactly the native subspace of `Λ × C(Square, M)` at the same family and physical map. At the fixed selected parameter this is the same compact-map fibre topology, not a new atlas attachment.

For the compact domain `Square = ChordInterval × ChordInterval`, pinned Mathlib's
`ContinuousMap.tendsto_iff_tendstoUniformly`
(`Mathlib/Topology/UniformSpace/CompactConvergence.lean`, line 335) converts the already required full-square uniform convergence to convergence in `C(Square, M)`. The definition of an induced topology and `tendsto_subtype_rng` (`Mathlib/Topology/Constructions.lean`, line 516) then give convergence in the original native carrier and its index-zero subfibre. The index-zero membership of the limit is already the conclusion of `unbroken-limit-convergence`; no continuity of the index function or closedness theorem is assumed here.

### Exact integration consequence

Replace the sole use of `zero-dimensional-compactness` in `finite-counts` by the retired action's original three inputs. Add source references for the existing native-topology definition and the pinned uniform/compact-open convergence theorem if desired. No new Open action is necessary. This is a conditional proof-route simplification while its analytic premises remain Open; it does not claim that fixed-index energy, index exclusion, unbroken convergence, or finite counts have been proved in Lean.

## 2. Continuity of the same corrected continuation maps

### Exact original conclusion and retained witnesses

`continuation-maps--breaking-native-continuity` asks that, for every allowed breaking b, the literal native recoveries `g_{b,R}` of the one coherent correction family depend continuously on `R ≥ N` as maps of the compactified square, with the compact-open topology. The correction family, inverse, tube, section, weight and phase are all the already retained ones.

The node cites the ordinary theorem `continuous_physicalMap_of_fixedSource` as a template and describes the continuation application as missing. That ordinary theorem has genuine ordinary-stage geometric hypotheses, so this review does not apply it to K or assert that those hypotheses automatically transfer. Instead, the two required continuity facts are already explicit conclusions of the continuation-specific producers.

### Exact local composition

Fix an allowed breaking b and a base neck `a ≥ N`. Use the local source and target identifications already required by
`continuation-maps--breaking-equation-continuity`.
In these same identifications, the original contract explicitly requires the physical tube readout to be continuous in the native compactified-map topology. Write this readout, restricted to its original coordinate region, as

`P_a(R,z) = the physical map of the original state g_{a,R}(z)`.

This is a map into the original `C(Square, M)`, including both tails and the boundary. It is not merely continuity on each compact subset of the uncompactified strip. This full compactified-map requirement remains in `breaking-equation-continuity` unchanged.

The existing conclusion of
`continuation-maps--breaking-coherent-corrections`
requires, for every such base neck a, continuity of

`z_a(R) = g_{a,R}^{-1}(x_{b,R})`

in that fixed source near a. Its correction clause already puts every selected zero in the original tube region and the selected source ball. Consequently the map

`R ↦ (R, z_a(R)) ↦ P_a(R, z_a(R))`

is continuous near a. Its value is the literal restored map of the same `x_{b,R}`. The existing `breaking-smooth-recovery` identification makes it exactly the same native recovery `g_{b,R}`, without selecting another zero, modifying its threshold, or proving another family of coordinate identifications.

Apply this reasoning on the relative neighbourhood of a in the closed ray `[N,∞)`. It works also when a = N. Since a was arbitrary, local continuity gives continuity on the whole original ray. The generic steps are Mathlib's composition of continuous maps, continuity of products, and `continuous_iff_continuousAt`; no new continuation analysis enters them. The readout is restricted to its existing coordinate region, so no extension outside that region is used.

### Exact integration consequence

Replace both occurrences of `breaking-native-continuity`, in `breaking-local-fullness` and `breaking-collar`, by its original three inputs. The same fixed-source continuity and full compactified-map readout continue to be separate explicit requirements of their current Open producers. No new source-frame choice, regularity result, uniform estimate, endpoint attachment, or global gluing theorem is added.

The conclusion proved here is only native-map continuity. It does not prove injectivity, an open image, coverage of all nearby zeros, boundary convergence, or compactness of a collar space. Those remain in their existing actions.

## Source identities and existing acceptance

All following project source hashes were recomputed from the reviewed checkout and matched its complete source audit. The two ordered-level source hashes additionally match their exact entries in `blueprint/evidence/native-ordered-continuation-levels.json`. The selected homeomorphism hash matches its `strictChecks` entry in `blueprint/evidence/native-continuation-zero-charts.json`. The native-topology hash matches the accepted `continuationClassLocalConstancy577a.sourceSha256` mapping in the complete source audit.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationClassLocalConstancy/Topology.lean` | `d7ffb30303cb86f6a3d23032cf5d06279f88de49b428d63ea45e6ee7c54276ce` |
| `JainFirst/Pairwise/NativeSelectedContinuationZeroChartsSelectedHomeomorph.lean` | `c4a3d7b8aac0ec85c9a67e83160cd7e623444a64e86e578e2eaac4e7e4b6d0f8` |
| `JainFirst/Unconditional/ContinuationCentralEquationPassage/OrderedSelectedCompact.lean` | `79411a9cac1577e2459b69af4fc32fabf211b2afcde276fb1f02a7cb98f7a500` |
| `JainFirst/Unconditional/ContinuationCentralEquationPassage/OrderedSelectedCylinder.lean` | `50d0d515c55cc6ce32a4e34ae2e9fe20915d875a75d3ff64020b477c8ae6df8d` |

The guarded ordered-level declarations are `compact_selected_ordered_continuation_levels` for the compact problems and `ordered_native_selected_levels`, `retained_cylindrical_ordered_levels_of_vertical`, and `retained_cylindrical_ordered_levels` for the selected cylindrical problems, in namespace `JainFirst.Unconditional.ContinuationCentralEquationPassage`. Their already accepted action covers the required original comparison problems; this review adds no restriction to an easier endpoint family.

The native-topology acceptance is the existing `continuation-class-constancy-577a/accepted/independent-acceptance.json`, read from the committed Git object rather than requiring another checkout copy. It records status `accepted`, proof source `0318bed02034cb3b7c20ec554aa084f38de1c51f`, and official run `48230401036`. Its SHA-256 is `90cd158e1547092b68fc000a1ea87e3bf6eb56f76cf07bd37d6445609283826a`. Only its topology definition is needed here; no class-local-constancy analytic premise is added to either candidate.

The zero-chart evidence SHA-256 is `b4f4f90eef421e021a4a54daed57ced6eed864ebe1adc0356182f6997e904976`. The ordered-level evidence SHA-256 is `eb25f8b190b3c2333c24beb8a76c93dd5d46d92885832fa2fb8f3c0b0ffed27c`; it records exact-source strict Lean verification and standard-three recursive axiom guards at source commit `2ca7c5661db3fe6c347e858fb284c7d52486f1d5`.

The Mathlib checkout was inspected read-only at the repository's pinned revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

| Pinned Mathlib source | Relevant generic fact | SHA-256 |
| --- | --- | --- |
| `Mathlib/Topology/UniformSpace/CompactConvergence.lean` | `ContinuousMap.tendsto_iff_tendstoUniformly` | `ec55afc2d484341c059a74c1e5d5f2c64aad39dec968e255772268cd3ed601e7` |
| `Mathlib/Topology/Constructions.lean` | Native/subtype convergence; `tendsto_subtype_rng` | `df2c42ead7d3ab360f12c6cc3c48f49cdb1732073a7586f8e1e4f100eb216be0` |
| `Mathlib/Topology/Continuous.lean` | `ContinuousAt.comp`; `continuous_iff_continuousAt` | `14b6c26b5d22be63134a1bed41bcd9ae7720b1b3fc1c0798a42d71e33feb615c` |

No compiler was invoked. This review records source identity, original-contract fit, the exact replacement proof, and a read-only dependency simulation; it is not a new compiler acceptance claim. Independent review and a separately validated graph migration are required before crediting either additional removal.
