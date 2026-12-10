# Residual reader: second compiler failure and exact repair

Every copied UTF-8 member of the original readable artifact from [run 48545012182/1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48545012182) is preserved here. Compiler records, source copies and index are unchanged. API metadata is serialized separately.

The original proof checkout was `2321bd20c5d10aebd82d392cdb5025e122598e4d`; its workflow producer was `eecf37fa07d6aae7489bfe2a2cd9237cc741f62c`. Artifact `16404809517` was 22,342 bytes, ZIP SHA256 `ce0c0cc02f19e64f6403be16a0ebce9b5a59ad772ad01f391844ca1f3cfcb9d5`. All eleven members (index plus ten indexed files) were independently rehashed against the exact ZIP before preservation.

The incremental run failed after 38.164788484573364 seconds. Its sole source diagnostic was an unused-section-variable warning at line 70 of the reader module, naming `[FiniteDimensional ℝ F]` and `[IsManifold I ∞ M]`. The required-target warning policy stopped the gate. The incremental audit elaborated and printed thirty originating declarations and nine required public heads; fresh replay did not run. These incremental observations are not fresh acceptance.

The original complete incremental log is 42,537 bytes, SHA256 `9e501d3b0ff7571f58714087144c3ec13d7d58bb0557d3a735a873810938a049`.

The repair inserts one theorem-local `set_option linter.unusedSectionVars false in` immediately before the documentation of `exists_uniform_preglueOutputReader_fibre_deriv_bound`. Removing that insertion reconstructs the entire prior source. Theorem headers, proof text, definition bodies, hypotheses and original witnesses are unchanged. Source SHA256: `075a90bbff26936d83f1c5dd3a01396aa72c98e134e0fafcd35a0acf374ef295`.

The independent review from commit `3d676cd2b1419be65f50c1be374f25f72b7cad4f` is copied unchanged. The same three-root manifest, exhaustive audit and pinned drivers remain mandatory. This checkpoint supplies no fresh acceptance, full sliced inverse or blueprint status change.
