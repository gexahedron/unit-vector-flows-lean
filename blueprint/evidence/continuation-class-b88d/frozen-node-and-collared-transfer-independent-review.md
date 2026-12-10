# Independent source review: frozen graph representatives and collared forest transport

Status: source review passed. These sources are isolated drafts; compiler acceptance remains pending.

## Exact sources and public scope

- FrozenGraphClassTransport.lean: 54fed01b465a169acf3f42bd85df19e9dcc1c518. Nine public declarations: five theorems and four definitions (frozenGraphShear, frozenLowerGraphPairMap, frozenOutgoingGraphClass, originalOutgoingGraphNodeClass).
- ActualCollaredForestClassTransfer.lean: 37325955c7c6b12248d62dc8d831564965c86adb. Two public theorems.
- CoefficientCollarClassTransport: 7e18b1514117b698b6fcb78e5f86ae842a5dfc5a, independently reviewed in53a02d3c9e8d8c97f4e8c72ed922a6c073598230.
- Concrete coefficient inclusion and graph-label equivalence: b6b0344cefb875843724487d19e015d966cdff1f and245aa5d2d34c6711de068039b0fe368bf897a3b7.
- Original coefficient-node source:24cd545910a56b6228ff47cd43a1a2e63e9101d9.

The pinned TopPair.ofSubsetHomotopy and TopPair.Homotopy.congr_singularHomologyMap interfaces were read directly. They require precisely the timewise source-boundary containment used below.

## The lower-disc map is a map of one relative pair

The vertical shear keeps the real coordinate and every original compact factor. At time one it sends the supplied lower profile to the reference profile; at every intermediate time the original lower support maps into the common coefficient support. The explicit homotopy therefore compares the original lower-pair inclusion with the shear followed by reference-pair inclusion.

The construction does not claim that the shear preserves the upper brane. That preservation is unnecessary: the lower-disc proof takes place in the single lower relative pair. Its relative homology pushforward is then injected as the false-labelled disc in PolygonClass. Homotopy invariance gives the required equality after coefficient inclusion, with the composition order and final symmetry correct.

## Exact original payload and integral node class

For lower discs, the outgoing representative is the relative homology pushforward of the same original disc. The analytic payload itself is retained; no deformed map is asserted holomorphic. For upper discs and spheres, the representative keeps the original maps and classes literally. The coefficientBoundary relative-class formula and literal sphere absolute-class readback identify each branch with the original coefficient-labelled payload.

The forest definitions use exactly T.forest.root i and T.forest.bubble i. No replacement forest, root selector, or independent node class is introduced. All comparisons are in full integral homology/PolygonClass, not only in area or Maslov evaluations. The uniqueness statements use the proved full inclusion injectivity.

The four public definition bodies are material acceptance evidence: a future exhaustive audit should print them losslessly, in addition to checking all nine declaration types and recursive axioms.

## Collared forest comparison

The second source explicitly retains six matching conditions in both theorem contracts: adjacent full paths, adjacent endpoint clocks, outer output path, outer input path, initial clock, and final clock. The raw square and the matched level sum are each expanded using the exact end-correction formulas. Only equal full correction squares are cancelled.

The same-node coefficient readbacks transfer the finite node sum. The remaining defect is the literal coefficient inclusion applied to the outgoing collared defect. Full inclusion injectivity proves the equivalence in both directions.

The eventual corollary preserves the supplied selector exactly and only applies that equivalence to the eventual coefficient identity. No new subsequence, empty-puncture hypothesis, or assumed collared conservation appears.

## Scope and readiness

The algebraic comparison assumes the actual coefficient conservation identity when used in its eventual direction. It therefore does not independently close the whole forest action; it is the exact final comparison once the analytic/surgery theorem supplies that identity. The graph representatives remain explicit and source-faithful to the original frozen payloads.

No mathematical correction requested. Local sphere-instance synthesis was separately discussed as a compiler-readiness issue; no new geometric or analytic assumption is licensed by this review.
