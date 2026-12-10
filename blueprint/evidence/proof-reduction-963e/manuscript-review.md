# Review of the revised manuscript

The mathematical review approved TeX blob `9ce71deec49b2a4665373f9d65a1fa4f7b6feae4` under the geometric hypotheses that remain explicit in the blueprint. The publication candidate `a4b6e45b9ff63242d3fd0704bfee99dd7ea471cf` additionally makes six prose substitutions: configuration terminology replaces informal tags, parameter-function terminology replaces clocks in the relevant passage, and “the original strip” replaces “the literal original strip”. These substitutions do not change a formula or a hypothesis.

## Mathematical checks

- The graph argument uses the inclusion of the kernel of a strip-count operator in its image. A square-zero identity is required only for the selected local four-generator calculation; a global curved identity is not silently reinstated.
- Independently chosen end operators remain distinct. Both fixed-end intertwining relations and both fixed-end homotopies are stated. The moving comparison uses the one roundtrip based at the incoming two-end module.
- The triangular calculation uses the off-diagonal identity and the indicated retract; no unproved diagonal square identity is assumed.
- Literal composition splicing, same-map smooth recovery and energy, genuine capped-class addition, and image-local openness are distinguished from the analytic constructions still open.
- Homotopy index classification distinguishes the fixed-state index from the joint parameterized index.
- The boundary shear is written in the direction that straightens the moving lower boundary; the inverse has the opposite sign. Its cutoff is constant near each boundary, and the original chords are transported and recovered.
- The final graph intersection conclusion is retained. The stronger cohomology and prescribed-rotation statements are explicitly conditional on their additional square-zero or transported-comparison input.

The paper does not declare the strict comparison between original selected-stage operators, normalized face-inverse estimates, native continuity, small-value uniqueness, or coverage complete. Existing geometric hypotheses and selected witnesses remain visible.

## Build and reference checks

The separate hosted manuscript workflow compiles baseline and revised TeX, preserves existing labels and bibliography keys, checks all 88 manuscript reading locations against the generated PDF, and rebuilds the active blueprint with the original validator. Its generated receipt is in `paper/build-provenance.json`; mathematical approval does not substitute for that build or for a fresh Lean proof check.
