# Independent contract review of the initial explicit forest cut state

Reviewed declaration source: OriginalCoefficientCutState.lean, blob d870e6014bc4487730e3bbfe68c949a62d1629d4.
Status: source-only declaration review. Existence, initialization, update, compilation and final induction are not certified here.

The cut definitions use the original chart edge, center, signed-scale absolute value and supplied radius. The support is the full closed circle intersected with the strip, or the full compactified lower/upper rectangle pulled back to physical coordinates. Seams and the entire protected cap are retained.

The state retains the original forest and original payloads. Its processed set is downward closed. It records full original end paths at every index; literal labelled-square memberships; nonnegative radii; radius growth and the physical, parent-relative and all-incomparable weighted width limits; vanishing cap/exterior error; and pairwise frontier separation. The exterior estimate quantifies outside ALL current frontier cuts, as required by the reviewed restoration argument.

The stored class equation is an invariant of already completed cuts, involving the actual original square and sum of the exact coefficientNodeClass values. It is not an assumed final equation or next-cut conclusion. The definition supplies no modified-map PDE, next-cut callback, whole-parent convergence hypothesis, energy-to-class inference, or replacement forest.

The reviewed scheduled-cut contracts c9317acffa1f5b30f488f4a95eb0bcac5c337dbb have exactly the full-cut cap/exterior behavior needed by this invariant: discs are constant on their full rectangle and are uniformly close outside it, while spheres are close on their full closed circle and unchanged outside. The update must explicitly propagate the accumulated error and prove absorption/disjointness; their proofs are not provided by this declaration.

For finite iteration, the initial common parent clock must be preserved through strict refinements. The existing state parameter permits this; the final induction should use a predicate that also records factorization through that initial clock.
