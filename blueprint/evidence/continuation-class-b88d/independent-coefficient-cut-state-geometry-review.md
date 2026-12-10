# Independent source review: initial/refined forest state and canonical cut geometry

Reviewed sources:
- OriginalCoefficientCutState.lean b90be5eec8878408a1147674c8a132bc7b6806da.
- OriginalCoefficientCutStateGeometry.lean 06976c5179c9ca94f6d3235cb320e9d9713cbbee.
The preceding declaration review is 658e2128af536c48a0bf3d8acb309634aecc1de6 for d870e6014bc4487730e3bbfe68c949a62d1629d4.

Status: mathematical/source-contract review passes. Compilation, the actual ready-node update and final conservation remain pending.

The state extension appends only its literal original-map initial state and coherent strict refinement. The initial processed set is empty, so all frontier properties are vacuous; its error is zero and class sum is empty. The refinement composes every map, radius, error and actual source index with the same strict clock, leaving original nodes, classes and full end paths unchanged.

The geometry derives the required support properties from the actual cut definition. The disc support estimates use the original closed signed rectangle, literal lower/upper center, and eventual width in [0,1]. Width nonnegativity comes from stored radius nonnegativity; its upper bound follows from the physical-width limit. Literal centers follow from the original chart shapes on the same selected clock. No independent support bound is stored or assumed.

Every full cut lies in the closed strip. Its physical support is bounded by twice its displayed width. Outside a full cut, the original full circle/rectangle exterior is obtained, including seams. The state corollaries put these facts in the exact forms used by the actual parent-restoration theorem. In particular the factor two is retained in the support radius, while the exterior uses the actual uninflated radius.

The update still must construct its new continuous square through the scheduled primitives, prove absorption and retained-cut disjointness, accumulate the cap/exterior error, preserve full ends and insert the literal original node class. These sources do not supply a future-cut callback or assume that update's conclusion.
