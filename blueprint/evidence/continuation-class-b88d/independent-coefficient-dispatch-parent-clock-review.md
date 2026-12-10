# Independent review: actual payload dispatch and common parent clock

Reviewed sources:
- OriginalCoefficientReadyCutUpdate.lean cdd50c2747fb67dc51462211d058cd707f8e8565.
- OriginalCoefficientStateParentClock.lean 5e6ca634b4cb8b27019651bfcba82e2826709cad.
Prior complete update review:7ab7cb284a03c0066fc9247154c0e27a40e1ac38.

Status: source and mathematical contract review passes. Compilation and fresh acceptance remain pending.

The entire earlier private state-insertion proof and all three case constructors from d780913068ac39d4685efb473facb55907217b34 are byte-identical in cdd50. Its added dispatcher analyzes the same original frozen payload. For a disc, the original domain excludes a plane chart, while the literal root-coordinate theorem identifies its actual boundary edge from the saved root anchor and the already retained equality T.forest.root = Q.root. No payload/shape equality oracle is added. For a sphere, the existing boundaryless manifold's extended chart at its actual attachment point supplies the required local chart.

Exact primary sources checked: PhysicalForestRootLevelOuterRayShape dd0f69caac02a338f5bad7409417e231032a3bbe, especially literal_edge_root_coordinate; Mathlib pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842, IsManifold/ExtChartAt 5256b308754a9647c09bdd4dd2a3b90c5880a0ec, including chart membership, both continuity statements and open target under I.Boundaryless. The actual all-site extraction41299554bf71540c1bf67a180b3db462162f7da0 retains the required root_exact field.

The common-parent-clock theorem invokes the original ready-parent whole-domain result5e97e6a1eda3dd51028abd9642f63e3e433ebf33 once. Its clock is chosen before every later strict refinement, processed finite set, ready node and current construction state. Direct children are on the processed frontier; the stored parent-relative widths give the child's required ratios. Canonical state geometry supplies full support and exterior readback. Caps and all-frontier exterior errors are then passed literally to the restoration theorem.

Thus the actual common-clock theorem discharges the hRead needed by the case constructors for every actual ready state on that clock. It does not introduce whole-parent convergence as a new state field or analytic callback. The remaining geometric inputs to full construction are the stated fixed-label retractions, closed smooth embeddings and actual label-inclusion witnesses. The finite induction must still compose its selectors and instantiate this clock and dispatcher; that consumer is being written separately.
