# Original state coefficient: fibre composition repair

This revision changes one proof expression in `SpatialCoefficientFirstJetLp.lean`: the chain rule now explicitly composes at `ξ z` with `fun y : E ↦ (background z, y)`. The outer derivative is still the original derivative of `F` at `(background z, ξ z)`; the background is held fixed for the fibre derivative. The theorem statement, witnesses, hypotheses, coefficient formula, other implementation owners, audit, manifest, and parser are unchanged.

The diagnostic is from original source `e1cd853632ea8c1f6bd071a836ed0fecdf040af2`, run `48645294023`, attempt 1, job `149505621698`, incremental log SHA256 `e6936c84b577061c41732e580b59a6235a1305b1414a131e8ab9699a7f6109f8`. That failed run did not reach the fresh-source gate or audit, and is not acceptance evidence. This repair still requires its own successful fresh-source build and independent actual-origin audit review.
