# Independent source review: original forest induction and final-root windows

Status: source review passed. Neither this note nor the cited drafts asserts compiler acceptance.

Repository: gexahedron/unit-vector-flows-lean. Scope: continuation-maps--level-class-conservation (#242), which remains Open.

## Exact reviewed sources

- OriginalForestPostorderInduction.lean: 151616c8b0e4592279578f332cd02504e515f346.
- OriginalRootCutLevelWindows.lean: 9591f3a62a7d750eafa9e95cdc4a94caace88ede.
- Supporting cut-state contract: OriginalCoefficientCutState b90be5eec8878408a1147674c8a132bc7b6806da.
- Supporting full-cut support geometry: OriginalCoefficientCutStateGeometry 6438421d7c30a04fc27c23ede896a7ab9f55c412.

## Finite induction

The induction uses the cardinality of the original finite unprocessed set. It obtains an actual original node whose direct children are processed, inserts that node, preserves the actual downward-closed processed invariant, and decreases the complement cardinality by erasing an element proved to belong to that complement. The original forest and parent relation are never pruned or replaced.

The generic State and step are the induction principle's parameters; this source itself does not assert that a geometric state or step exists. The actual finite consumer is separately responsible for supplying the constructed coefficient cut step. The second theorem proves the full processed frontier equals precisely the original parent-none nodes, by inspecting the same original Option-valued parent.

## Final-root cut windows

The finite geometric lemma applies to arbitrary supplied sets with an explicit full support bound. From translated-center convergence and widths tending to zero it obtains one common longitudinal bound. The proof uses the actual complex norm triangle inequality and |Re z| <= norm z; it does not assert that the complex-to-product identification is isometric. The finite sum over all indices gives a common bound even when the selected family is empty.

The state theorem discharges those premises with the literal original anchor limits and the state's proved full-cut support estimate, including its factor two for signed rectangles. The physical smallness field yields the factor-two width limit on precisely the final root frontier. The selected level shift remains a(level(Q.root j))(R.select(σ n)); no substitute root or new localizing assumption occurs.

This gives eventual containment of the entire canonical root cuts in fixed longitudinal windows. It makes no target-image, longitudinal neck convergence, or final conservation claim.

No mathematical correction requested. Strict compilation and exhaustive actual-origin/axiom/type verification remain separate gates.
