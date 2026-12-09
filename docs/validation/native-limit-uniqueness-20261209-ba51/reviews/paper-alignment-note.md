# Paper alignment: designated native index-two limit uniqueness

**Independent review by `/root/paper_audit`.** The implemented statements match the uniqueness part of the paper’s §3 index-two boundary calculation using the repository’s existing explicit endpoint-convention dictionary. No unresolved paper mismatch or required manuscript edit was found in this scope. This note reviews mathematical scope and interfaces; complete native compilation and exhaustive recursive-axiom acceptance remain separate gates.

## Paper and original action

The paragraph surrounding `eq:pair-square` in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` uses the boundary of the one-dimensional quotient of index-two strips. Its boundary types are positive broken strip pairs and Maslov-two discs on either original boundary. Rigid strips are actual nonstationary index-one solutions modulo longitudinal translation. The later paragraph `eq:fixed-index-energy` supplies the common-energy setting; it invokes compactness, regularity and index restrictions separately.

Blueprint action `ordinary-low-dimensional-compactification--limit-uniqueness` asks that two **designated** targets of the same original unary configuration sequence agree, for the retained ordinary/trine pairs and every ordinary stage, including the empty stage. The designated assignments are the original one-level interior building, `positiveFaceBuilding`, and the published minimal-disc face building. It explicitly does not claim existence of limits or injectivity on buildings that never arise as limits.

`Main.lean` addresses that exact same-configuration statement. `Consumer.lean` additionally closes the source-lift distinction in the existing `Gluing.nativeConv` API: two witnesses may use different configuration lifts of the same original moduli sequence. Pointwise equality of the original moduli points gives actual longitudinal source translations; transporting the supplied readings allows the same physical uniqueness proofs to compare those lifts. Thus the direct consumer theorem really has the uniqueness conjunct used by `Gluing.FibreConvergence`.

## Six comparisons

| Target types | Mathematical step |
| --- | --- |
| Interior / interior | One complete profile exhausts the original energy. A competing nonstationary profile has bounded relative centres along a subsequence and is the same actual map up to longitudinal translation. |
| Interior / broken | Both nonstationary broken profiles would each equal the complete profile in energy, contradicting the original broken energy sum. |
| Broken / broken | Exact energy accounting and the order of the two diverging centres identify the complete intermediate chord and both original rigid quotient points. |
| Interior / disc | A fixed compact interior strip window carries positive original density, while the actual disc reading exhausts that density in a shrinking boundary core. |
| Broken / disc | The same contradiction uses the actual outer nonstationary broken component. |
| Disc / disc | Positive captured mass and exterior exhaustion force equal boundary sides and controlled relative nodes; compact comparison excludes degenerate relative scales and gives a positive affine half-plane change, which identifies the full marked-disc fibre and the original face. |

The consumer handles both orders of each mixed pair, giving all nine ordered cases. It does not derive equality merely from matching energies, indices, endpoint values, or disc areas.

## Retained data and family scope

`FamilyConsumers.stage_nativeConv_unique`, `base_nativeConv_unique`, and `trine_nativeConv_unique` concern the literal published assembled building assignments. The ordinary statements retain the supplied `P`, `P.data s`, all stages `s`, and specifically `s = ∅` for the base pair. The trine statement retains the supplied `F`, `aL` and `F.data aL`. Every statement keeps the complete original input/output Hamiltonian chords, the original one-dimensional moduli sequence and the full integral relative-class parameter `B` of `StableCompactification`.

The geometric arguments use actual published strip/disc readings and their original physical density. A supplied disc reading keeps its side, representative, scale and area; changing the native source lift changes its node by exactly the corresponding source translation and preserves all jet clauses by equality of the reading functions. No arbitrary full-building convergence invariance is assumed. The family theorems discharge the compact physical-mass, area and embedding/chart inputs using accepted results for those same original data. Closed uniqueness contracts construct `Nonempty FullBuilding` from the actual first moduli point, so they do not add an existence premise or exploit an empty target carrier.

## Existing endpoint-direction dictionary

The manuscript writes `x→y` for a strip with `x` at physical `s = −∞` and `y` at `s = +∞`. Native `Strip input output` places `input` at positive infinity and `output` at negative infinity (`Floer/StripCore.lean`), with the increasing compactification parameter in `Floer/StripDomain.lean`. Thus the same physical paper strip `x→y` has native type `Strip y x`. This is an established convention dictionary, not an unresolved discrepancy: the repository already has explicit bridges.

- `Pairwise/TrineHeightFiniteDifferentialConvention.lean` proves `nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose`, and equivalences for matrix vanishing and the square identity. Its entry theorem uses the same original strip, oriented relative class and coefficient; it reverses no strip and inverts no weight.
- `Pairwise/NativeCylindricalDiagonalCounts.lean` proves the generic `increasingIsolatedMatrix_eq_transpose` and the actual stage adapter `stageIncreasingMatrix_eq_transpose`, again retaining the original carrier and exponent. `NativeCylindricalDiagonalActual.lean` explicitly reads the original physical endpoints in the paper’s negative-to-positive direction.
- `Pairwise/NativeSelectedStageChainClass.lean`, theorem `strip_boundary`, gives the original oriented boundary as `chordEndChain input − chordEndChain output`. Under the same dictionary this is the paper’s `e_y − e_x`; the class is unchanged.

The uniqueness statement ranges over all full chord fibres, so it applies in either naming convention. Its ordered broken proof follows the native coordinates exactly: the outer component is at `c−σ`, the inner component at `c+σ`. Together with the existing bridges, this requires no manuscript change or new coordinate reversal. This review does not claim to reconstruct the separate differential-square proof merely from these convention identities.

## What this does not establish

The result proves uniqueness among the designated index-two limits, including the actual quotient-level consumer. It does not prove extraction or existence of limits, face exhaustion, no-sphere classification, regularity/transversality, gluing/collar existence or coverage, boundary finiteness, the remaining conjuncts of `FibreConvergence`, full compactification acceptance, or the differential-square identity itself. These are separate parts of the paper’s finite-boundary argument. It also does not assert uniqueness of arbitrary rooted `FullBuilding` values outside the designated canonical range; the separate rooted-convergence encoding issue is not repaired here.

At this review checkpoint, the narrow physical strip/disc cores have exact-source checks, while complete native adapter/consumer compilation and exhaustive action acceptance are still in progress. The blueprint action must remain open until those required gates are satisfied.

## Reviewed source fingerprints

- `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`: SHA256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.
- `blueprint/milestones.json`: SHA256 `7af1f2e93aaa5218b30b359e888d578a4cd291e6512b4c50688ceb49065268a7`.
- `JainFirst/Unconditional/NativeLimitUniqueness/Main.lean`: SHA256 `9d5f59ff7abf48a0f983afde2bfd331412facc84fb6534d052aa352c2b741bb2`.
- `JainFirst/Unconditional/NativeLimitUniqueness/Consumer.lean`: SHA256 `f06ce93a3341d50297cac920e303e96090811a83e74ffd403dd29e3d9b20d43e`.
- `JainFirst/Unconditional/NativeLimitUniqueness/FamilyConsumers.lean`: SHA256 `99f3afc055b9c0cea704e0f3758e208c1128c31a42669ae05247e5cd1d4386e1`.
- `JainFirst/Floer/StripCore.lean`: SHA256 `02334ef0142cf7d7355080aa10bc31cb69a382b2f0ba86961f65f84803debc56`.
- `JainFirst/Floer/StripDomain.lean`: SHA256 `838141116f23eb85b7ba97d6c3c346008fd9a7091818b65c5b822a1e88d22b93`.
- `JainFirst/Pairwise/TrineHeightFiniteDifferentialConvention.lean`: SHA256 `4355218f25f94c14f20bd34ae37294b3da81065357745400280be64d5262d64c`.
- `JainFirst/Pairwise/NativeCylindricalDiagonalCounts.lean`: SHA256 `00f3ec842b85cec16110dc8577edea55625856b1c8616f4d26da9e80b2dfa8e4`.
- `JainFirst/Pairwise/NativeCylindricalDiagonalActual.lean`: SHA256 `1fffb72fd6dc5221424ff981bdd8f887ce42d74089d7390b4448d4d7c4e164ce`.
- `JainFirst/Pairwise/NativeSelectedStageChainClass.lean`: SHA256 `481f47f7493a37498806de030ee220b5082216c5f4c995f7e3e8bfbdcd729bca`.

## Family dependency reduction

Independently compared the latest Main and FamilyConsumers proof changes with the published DiscNativeConvergence.Families.stage_area and trine_area. The four inline case proofs are exactly those published proofs: the graph-vertex and graph-stage native Maslov-area identities for the two Option cases, and the original trine native boundary-area identity for each Bool case. The unnecessary broad Families import is replaced by the direct accepted geometry/area/chart imports. No theorem statement, retained P/F datum, full chord, relative-class stratum, designated building assignment or closed-contract premise changes. No new module or public theorem is introduced; the contribution remains 28 implementation origins and 114 required public heads. Source/native consumer compilation remains a separate gate.
