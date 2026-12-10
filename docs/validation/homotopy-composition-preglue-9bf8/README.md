# Composition preglue: construction and validation

Action: `continuation-homotopies--composition-preglue`.
Claim: https://github.com/gexahedron/unit-vector-flows-lean/issues/243
Contribution: https://github.com/gexahedron/unit-vector-flows-lean/pull/246

## Mathematical scope

The four implementation modules construct the literal physical splice of the two original moving continuation solutions. They retain the same selected cylindrical datum, opposite comparison families and member parameters, complete common and outer chord paths, and prescribed windows. The construction covers both directions and every proper stage, including the empty stage. It introduces no phase or independently translated continuation component.

`exists_uniformSelectedPreglues` chooses one neck threshold before every member of the full native index-zero composition carrier. Beyond the unchanged retained-data and original-family hypotheses, its remaining unfinished prerequisite is finiteness of the two complete index-zero fibres, exactly the original `continuation-maps--finite-counts` obligation. Full middle and outer chord finiteness is derived from the existing retained-data results. `selectedSplice_exact_middle` identifies the same homotopy coefficients with the retained autonomous datum on the fixed splice interval for every relative parameter; `selectedPreglue_relative_residual` records where that parameter enters. No zero-residual or solution claim is made.

## Validation status at this source checkpoint

All four implementation modules (Generic, Tracks, Selected and Main) pass fresh bounded warning-as-error diagnostic Lean checks against source-qualified warm inputs. The final Selected and Main checks returned exit 0 with empty logs, stable source/import bindings and complete output facets. These local diagnostics do not replace the required current Lake/controller and hosted fresh-check acceptance.

The exhaustive Audit diagnostic was terminated by SIGKILL before emitting any transcript or output facets (gate exit 247 after 108.78 seconds). This supplies no executed audit result. The audit remains unchanged: it checks all 34 required public heads and every declaration originating in the four implementation modules, including generated/private declarations, full types and relevant definition bodies, and rejects any recursive axiom beyond propext, Classical.choice and Quot.sound. The standard hosted job has the required larger memory limit and must complete before acceptance.

Earlier failed hosted runs are preserved below. The final source repair addresses a reproduced section-variable elaboration issue: dependent local notation used in a later variable-command type captured an unavailable section variable and introduced compiler error-recovery terms. Expanding those captured terms explicitly in the affected variable-command types resolves the diagnostic failures without changing the mathematical carriers, maps, hypotheses or conclusions. The pinned-compiler minimal reproduction and its corrected version are in section-variable-capture/. Main also resolves ordinary profile simplification and proof-valued local-instance style errors.

Independent original-contract source review found no paper mismatch. Full executed types/axioms, current-controller receipts, authenticated compiler/cache bindings and final independent evidence acceptance remain pending. The active blueprint action remains Open at this checkpoint.

## Integration baseline

This checkpoint incorporates main commit `21ca3137619885117cfc1190e93abbbeec0471dd`. Complete recursive Git-tree review confirms that no previously existing project Lean source changed or disappeared relative to the construction baseline. The original action and all four prerequisite records are unchanged. Toolchain, Lake configuration and common controllers are identical. The standard workflow gained a donor-restore step restricted to two other named branches; that condition is false for this contribution, and its incremental/fresh commands are unchanged. The two exact integration reviews are in reviewer/.
