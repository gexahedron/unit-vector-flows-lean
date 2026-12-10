# Independent mathematical review: two boundary-assembly retirements

## Review provenance and decision

This report reconstructs the completed independent review after the execution host reset cleared `/tmp`. The mathematical contracts and sources had been inspected against main `188fe6093c418124f56034e20da6e59f71b024e6`. This reconstruction does not claim that a later graph integration or a new Lean build has been verified.

Accept these two Open-action retirements:

1. `continuation-maps--boundary-gluing`;
2. `strip-gluing`.

Each target follows directly from its retained inputs and already formalized generic constructions. Keep the original tagged carriers, chosen recovery families, native convergence relation, class attachments, and multiplicities. Archive the complete original node records; replace dependencies by the original prerequisite unions without changing the surviving analytic producers or their statuses.

At the original pinned baseline there were 733 active actions: 612 Proved, 110 Open and 11 Conditional. These two retirements alone remove two Open actions; they do not justify promotion of a compactification, coverage, or class-attachment producer. Do not count the 15 earlier retirements merged in PR263 again.

## 1. Fixed-continuation boundary gluing

### Original contract

`continuation-maps--boundary-gluing` asks that every allowed broken boundary configuration of the one-dimensional fixed-K continuation fibre have a recovery collar in that same continuation compactification. Its sole direct prerequisite is `continuation-maps--breaking-coverage`, and its sole direct consumer is `continuation-maps--one-dimensional-compactification`.

The original coverage action already retains the embedded cofinal recovery curve, its exact physical-neck readback, its native index and class membership, and the criterion that convergence to the designated breaking means eventual membership in every tail. The recovery image is open in the original one-dimensional native fibre. The global compactness and Hausdorff arguments occur downstream.

### Existing generic construction

`JainFirst/Unconditional/Gluing/CollarAssembly.lean` defines `FaceCollars` by an open interior image and a homeomorphism from a positive interval to that image. Its canonical space has underlying carrier `I ⊕ F`. Neighborhoods of a face are that same tagged face together with tails of its supplied collar.

The declarations `FaceCollars.closedCollar_zero`, `closedCollar_pos`, `continuous_closedCollar`, and `isOpenEmbedding_closedCollar` extend the given punctured collar at zero by the same `Sum.inr` tag. The theorem `tendsto_inl_nhds_inr_iff` identifies convergence to a face with eventual membership in every collar tail.

Apply these declarations directly with the supplied fixed-K interior and breaking carrier. No new map, gluing length, asymptotic chord, representative, datum, weight, energy theorem, class theorem, or injectivity result is needed. The exact all-tail conclusion already belongs to the coverage inputs. The collar is a direct output of the existing `FaceCollars` construction on those inputs.

This argument is specific to the fixed-K canonical collar construction described by the original evidence. It does not silently replace the separate H parameter-convergence topology by a new collar topology. The H collar case is reviewed separately, including its endpoint embedding in the originally supplied topology.

### Consumer substitution

At `continuation-maps--one-dimensional-compactification`, replace `boundary-gluing` by its existing `breaking-coverage` input, with all original ancestors preserved. Keep the global compactification action Open. Keep native extraction, unique limits, class identities, energy convergence and quantitative coverage charged exactly where they already occur.

## 2. Ordinary strip boundary identification

### What the target adds

`strip-gluing` asks for the correspondence between boundary points and the specified broken-strip or minimal-disc configurations, including their classes and multiplicities. Its original prerequisites are `ordinary-low-dimensional-compactification` and the Proved `strip-gluing--broken-end-acceptance`.

The first prerequisite already constructs the compact Hausdorff one-manifold on the original one-dimensional quotient disjoint union the finite tagged broken and disc faces, at the same fixed endpoints and class. It includes the intended tagging and multiplicities. The canonical generic construction states that its boundary is exactly `range Sum.inr`.

There is a canonical equivalence from the tagged face carrier to that boundary: use injectivity of `Sum.inr`, its equivalence with its range, and the supplied boundary equality. This set-theoretic identification does not quotient configurations by their underlying physical maps, weights, images, or class values. It cannot collapse distinct boundary tags.

### The positive branch

The actual positive branch retains ordered isolated pairs. Existing declarations `isolatedOrbitTriplePositiveFaceEquiv` and `positiveNativeFace_natCard_eq_isolatedOrbitTriples`, including their ordinary-stage and trine versions, identify precisely that finite tagged native branch with the original ordered isolated-orbit triples. The full positive-face injectivity statement is already the retained `face-list--face-building-injectivity` ancestor.

The native passage at a broken end remains supplied by the Proved `strip-gluing--broken-end-acceptance`, including `ClassFibreCollar.ofStrip`. This retirement does not remove that passage or replace it by an abstract face count.

### The stationary-disc branch

The inspected actual carrier is `Floer.V2.StableEnds = PositiveBroken ⊕ StationaryBubbles`. At unary strip arity, `StationaryBubbleAt` is the appropriate subtype of a sum of the two exact Maslov-two evaluation fibres, one at the lower endpoint and one at the upper endpoint, together with the condition that input and output agree.

For unequal endpoints this branch is empty. For equal endpoints it is literally the tagged sum of those two marked-disc fibres. Proof irrelevance of the endpoint-equality witness introduces no additional multiplicity. The sum tag distinguishes the two boundary sides even when underlying maps, classes or weights coincide. The evaluation-fibre element retains the marked disc and its attaching point.

`stationaryBubbleClass` is the literal labelled insertion of that disc. The stationary strip contributes the zero class. Thus the original disc class, side, marked point and multiplicity survive the canonical boundary identification exactly.

The homological or matrix consumer still has to evaluate these classes and apply the original character. This review does not identify a general native count with the paper's weighted matrix without its retained adapters.

### Avoid the defective broader interface

Do not invoke the old unrestricted `CompactificationFibreAcceptance`/`FullConverges` interface or assert exhaustion of arbitrary stable buildings. The deduction uses only the chosen compactification on its designated tagged carrier. The original raw extraction, marked-node attachment, every-tail coverage and limit-uniqueness obligations remain required. It does not upgrade a selected two-level statement to an all-arity compactification.

### Consumer substitution

At both `pair-square--curved-identity` and `pair-square--local-height-curvature`, replace `strip-gluing` by both original prerequisites, preserving their entire surviving ancestor sets. Keep these weighted identities Open until their actual class/weight applications are discharged.

## 3. Exact source bindings inspected before the host reset

The following source blobs were independently fetched at the pinned baseline and compared with the inspected local source using Git blob SHA-1, not merely file names:

| Source | Git blob |
| --- | --- |
| `JainFirst/Unconditional/Gluing/CollarAssembly.lean` | `7128fa3359b1f685b472cd7726de3f353942b71a` |
| `JainFirst/Floer/V2/Bubbling.lean` | `e2f27e1d4fadb15d35c334250bbd482099aeb3c7` |
| `JainFirst/PSSClassCounts.lean` | `34909c08895f825e9b788164e447f7a93db7907e` |
| `JainFirst/Unconditional/NativeClassFibreBrokenAcceptance/PositiveFaceMultiplicityCore.lean` | `5c0b962a1e56128859bed5f14c00e9eea02ccec3` |
| `JainFirst/Unconditional/NativeClassFibreBrokenAcceptance/PositiveFaceMultiplicity.lean` | `42985076cc6e04cd66882bd866618d826129f604` |
| `JainFirst/Pairwise/EdgeReplacement.lean` | `6c64664336ee986f79e87fe3aeea7a703f52961d` |

The corresponding SHA-256 values recorded in that review were, in the same order:

- `ccda0621377dfc19fdf7c9329afb6a388d0cd08a84e43ba9cdd5b1d72a304fa9`;
- `891a9f6cf0be6ecef96c1aeac183169cf598446b245beee0c728d239b2bab2b5`;
- `2c16f1939844a75ea40ab724dcad43a05fb3da2d5e0f404d871d37d54c502bdb`;
- `3f62bc93114f56929b483dcbafd4e96780969a5e7f400405f38573470c7eb3e6`;
- `4957c6b00f6ba06bb3cb4d3e05c3fc6bbd1a692b56947c086368f70678d17770`;
- `7301851a86ca68a8f035ac2ec3bdccea59896cc2a50f9f4d752f6d2c31e5947e`.

## 4. Honest accounting

These are two generic-consequence retirements. No surviving action is marked Proved by this review. Their complete old records and deduction reasons must remain archived. Preserve the active theorem, all selected witnesses and the original carriers. The later integrated graph must be checked independently for exact prerequisite-closure preservation and net counts; this reconstructed mathematical report is not that later integration check.
