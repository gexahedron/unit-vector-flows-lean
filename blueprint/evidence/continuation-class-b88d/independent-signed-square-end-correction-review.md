# Independent review: full signed endpoint corrections

Reviewed source: SignedSquareEndCorrection.lean 67c8a899bcf2ba29f04e13bab8d820601d3ecdbf.
Status: mathematical and complete source-contract review passes; compilation and fresh origin/axiom auditing remain pending.

The source uses the ordinary continuous cube with the two transverse horizontal faces as distinct labels. The cube is contractible; each labelled face is explicitly homeomorphic to the square and hence contractible. The exact finite-label theorem polygonClass_boundary_injective_of_contractibleSpace therefore applies to these source classes.

The four vertical faces have the same literal endpoint boundary expression in the claimed signed combination. The existing signedSquareClass_boundary formula gives right end minus left end and the original labelled endpoint pairs; expanding its additive maps makes the combination cancel. Pushing this source identity through the actual continuous homotopy gives
  class(final) = class(initial) + class(right endpoint family) - class(left endpoint family).
The two full endpoint squares are retained. There is no fixed-end shortcut, omitted correction, new prism assumption, scalar invariant, or ambient contractibility assumption on the actual target.

The second public theorem cancels these corrections only under equality of the complete two-parameter left and right end families. Its explicit signedClass_congr helper handles the dependent boundary witnesses after map equality; it does not strengthen the endpoint hypotheses.

Exact primary sources read:
- SignedSquareClassCore43292e6ac7e14d8fe3b0ed7792334f6ad85f42df: signedSquareClass_boundary and signedSquareClass_map, with the displayed signs.
- ClassInvariant2ConeCorec6b21402f56cbd00479412d1b4d58ee1d3897d7d: boundary injectivity for contractible ambient and labelled spaces, with finite label set.
- SignedSquareHomotopy3bc75b270d470adcedc99fedbe09e307cd8b152a: the existing genuinely fixed-full-end comparison and source-boundary method.
- Pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Homotopy/Contractiblee800a9424cec43919376ec4185ea2d9f33b9439e: Homeomorph.contractibleSpace transfers target contractibility to the source, as used for the cube faces.
- PinchedStripHomotopySourceacf2b236f13a2b799a35be487beda6223b3bd60f: the existing face equivalence/contractibility pattern.

The direct ClassInvariant2Cone import makes the dependency explicit. Actual retained collar maps, endpoint readbacks and same-node frozen-brane transport must still be supplied by their concrete adapters.
