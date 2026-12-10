# Independent source review of actual ordinary half-strip recovery traces

**Result: PASS for the complete source mathematics, quantified witnesses and inspected API applications. UNCOMPILED: no kernel, fresh-build or audit acceptance is claimed.**

## Immutable source

The reviewed source is [NativeContinuationPreglueOrdinaryHalfStripTrace.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/c26d8fadadcea92bf44a9b21dd7daceb3baa6a21/docs/research/continuation-readout-retention-6e96/ordinary-halfstrip-trace-candidate/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripTrace.lean) at commit `c26d8fadadcea92bf44a9b21dd7daceb3baa6a21`.

- SHA256: `fb88c4177f5e35ba7637a2a70d170f2285d34371d36bbf3c4ef5894c0de8c699`.
- Git blob: `ff9211eb2aaeb0e5ed31c926869557904475b0ae`.
- Size: 19,386 UTF-8 bytes, 349 LF-terminated physical lines.
- Explicit source inventory: two public theorems, one private theorem helper, and two local instances. The local instances supply the existing exponent fact and properness of the finite-dimensional jet product. Generated declaration counts are unknown until elaboration.

I read all source lines and the frozen author scope/provenance records. The two public declarations are `exists_negative_actualOrdinary_halfStripRecoveryTrace` and `exists_positive_actualOrdinary_halfStripRecoveryTrace` in `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft`.

## The initial witness remains the same throughout each theorem

Each signed proof invokes the stronger initial supplier `exists_originalOrdinary_regionalRecovery_withTrace` once. The conclusion retains its complete tuple `ρ, U, Q, B, ε`: positive radius, open feature domain, original feature-range containment, smooth reader, reader zero at the original core, the global physical recovery identity inside the original `C.tube.radius`, the shift-independent regional first-jet estimate, and the two-sided brane-to-original-plane certificate.

The later ambient estimate is attached to that literal Q. The proof does not obtain a different reader for the boundary, does not replace the ordinary completed section C, and does not shrink its tube radius or alter its planes or weight δ. The auxiliary ε controls how large the neck must become. It is retained before all neck lengths, start proofs, source positions and boundary choices.

This is a stronger initial existential selection. It provides no equality between a previously chosen weak supplier witness and a new strong witness. The negative and positive existential theorems individually choose a reader; no common reader between two independently invoked signed theorems is asserted.

## Actual half-strip boundary attachment

The complete half-strip estimates come from the frozen `AmbientOrdinaryHalfStrip` source `4287ed88`. The rate remains positive and strictly larger than the original δ. One positive ambient constant supplies both the closed-strip value bound and the full interior first-jet bound, with exponential factor `exp (-(rate * (R / 4)))`.

For each sign, the proof intersects the ambient estimate's eventual set with the eventual strict inequality `Bambient * exp (-(rate * (R / 4))) < ε`. No new endpoint estimate or trace derivative assumption is introduced.

For the negative half-strip, `s ≤ -R/4` and the original `T.preglue_at.four_le` imply `s ≤ 0`. For the positive half-strip, `R/4 ≤ s` implies `1 ≤ s`. These are precisely the production full-collar predicates at `stripParameter s`. The proof then uses the actual preglue's `atLower` or `atUpper` statement at that source point, followed by the original collar's `lower_eq` or `upper_eq`. The resulting physical value lies in the fixed endpoint graph or stage brane.

This uses the original full collar across the entire half-strip. It does not extend a width-one splice identity beyond its domain. The identity `(T.frames R hR).centre_map` binds that physical preglue to the actual frame family's centre.

The private endpoint-coordinate helper preserves the same longitudinal shift and identifies the two compactified transverse endpoints. The negative proof uses `z + (R, 0)` and `s + R`. The positive proof explicitly rewrites `z - (R, 0) = z + (-R, 0)` and uses `s - R`. The signs and both trace targets agree with the original ordinary recovery definition.

The literal ambient difference is then rewritten as the inclusion of that actual preglue value minus the inclusion of the same ordinary core value. The closed-strip estimate makes this difference strictly smaller than ε, including both edges. Applying the retained reader certificate yields precisely the claimed membership in `C.planes side (s + R)` or `C.planes side (s - R)`.

## API and dependency bindings

The initial supplier is the reviewed source `8029785720208ec0c47cbbb7da8b90f4f091df2afa01c010fae84a5aed6c57e0` at `0d195524f2e50f001d78406acbc2d302174bdaa8`. The half-strip source is `4287ed88092a1357582a10db68f595236090ea77e75ca33465426307c17a5bec` at `bbe0b97750423e88a60dad264ec502c2fdb31124`. Their independent source reviews are retained at `cbb127473562b6cd4004cb6d45e4641274beb5cf` in the research audit directory.

I inspected the following production APIs against immutable `823065e09d10b0251c770b0f399ce9424fd15f50` bytes:

| Repository path | SHA256 | Relevant contract |
| --- | --- | --- |
| JainFirst/Unconditional/ContinuationBreakingPreglue/Coordinates.lean | `9debf48f424b06a9e4fa6f86aacf8ba475105ab839ceda8325ddc856fce33b93` | Full negative/positive collar predicates and boundary equalities |
| JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean | `a46506114bff6039acdacbc66171f666ef42318f1476d8f2ff4fd77467a327a2` | Original preglue boundary membership, at-length conversion and four-unit start bound |
| JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` | Actual breaking frame family, preglue certificate and centre identity |
| JainFirst/Pairwise/MixedStageSpatialPlanes.lean | `c3a4e87f9821a74b1bd6cfa59b4e4a3920e7993125a65d3bcfb2ac2d775c5355` | Named endpoint branes underlying the retained ordinary plane certificate |

The feature and fibre finite-dimensionality specializations are explicit. No additional geometric trace-plane equality is inserted. The inspected source introduces no new frame bound, inverse, residual-zero premise or weighted translation isometry.

## Exact scope and remaining attachment

The conclusion establishes pointwise boundary values of the same recovered coordinate in the original shifted ordinary planes. It does not establish that arbitrary preglue `FramedSectionAt` tangent images equal those of a named valid endpoint brane, nor does support equality alone prove such a tangent-image identity. A later linear frame-map attachment must preserve the required original brane data and prove its own forward and reverse plane mappings.

The full first-jet estimate remains an interior statement. The closed-strip extension supplies values only; no boundary derivative estimate is inferred. The theorem does not itself construct a completed coordinate map, a bounded completed frame equivalence, coefficient covariance, a splice operator comparison, a phase column, or a sliced inverse.

This module is outside the exact five-owner `OrdinaryComparisonAudit` candidate. No manifest, controller, implementation source or compiled cache was modified for this review. The corrected growing-overlap dependency is `eb6c2f02`; its historical `6cef30a2` comment defect remains recorded separately. Every implementation here still requires a successful exact-source compiler run and a full actual-contract audit before acceptance.
