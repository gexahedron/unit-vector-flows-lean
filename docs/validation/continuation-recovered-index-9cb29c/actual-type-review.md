# Printed Lean contract review

**Result:** the inspected printed declarations implement the stated partial index and native-coefficient result. The original retained-atlas action remains **Open**.

This review reads the actual compiled declarations emitted by the final `FullAudit` diagnostic, including 23 critical public types and all nine expanded contract definitions. It is independent of the audit implementation and compiler execution. The reviewer authored the five native bridge modules listed in the JSON report; this is not an independent authorship review of those modules.

## Bound evidence

| Artifact | SHA-256 |
| --- | --- |
| FullAudit source | `b3ea4970e5ee3a8a9df8a4827650d343c45aaeb7328121f73dc162f289bc0230` |
| Diagnostic receipt | `a140173cfa34297a39fc84c0d6999a1846acdf17d393c145d76c83d87b878d86` |
| Printed audit log | `f7777ca05c9472303c0e56fb7c35eb4345d42a8ba2f077ca3924ac8e0f925108` |
| Real Lean executable | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |

The receipt records exit code zero, warnings as errors, and identical before/after inputs. All 17 implementation-source hashes recorded by the diagnostic match the reviewed files. The raw type strings, expression fingerprints, full contract bodies, per-origin totals, and source hashes are preserved in `actual-type-review.json`.

Inventory cross-checks cover all 96 required public heads and all 217 actual-origin declarations, including 45 private declarations. Each required head matches the corresponding actual-origin type and kind. The complete recorded axiom set is `propext`, `Classical.choice`, and `Quot.sound`. No printed type or reviewed contract body contains the audit ellipsis marker. These structural checks do not replace the separate complete executable-evidence review.

## Semantic findings

### Full preglue and corrected-state index one

The audited codimension-one theorem assumes surjectivity of the displayed phase and bijectivity of the actual restriction; it concludes Fredholmness and index one of the full operator. The derivative estimate is deduced from a quadratic remainder and differentiability, then consumed by the actual framed section at the original state.

### Original inverse preservation

The printed slice-equivalence body uses the original restriction as its forward map and the supplied Q, codomain-restricted, as its inverse. The printed reinclusion theorem is equality with Q and the operator-norm theorem is exact equality. Raw-Q fixed and family consumers retain the original full-source norm bound.

### Actual coordinate and coefficient construction

The printed correction-jet bound and background constructor require the existing framed readout, actual core correction, literal recovered map equality, and full native end jets. They add no coordinate-derivative-bound assumption. The recentered coefficient constructor produces the record from these data, rather than asking for an assumed coefficient identification.

### Physical continuation identity

The printed zeroth-coefficient identity contains both derivatives of the original correction and the original continuation datum. The definition bodies implement G(z,xi+x) and xi_s+G(z,xi+x)xi_t+H(z,xi+x). The source is still the original weighted space and trace planes; only a new local chart radius is used.

### Completed section and derivative identification

The printed map and frame theorems identify the actual recentered tube with the original tube at b+x. The section identity is EqOn the new open region, not global. The printed state-linearization body is the canonical spatialLinearization, and its equality with fderiv of the original section at b is a theorem, not an input.

### Family tail

The original-right-inverse family result retains the displayed frames, phases, Q, corrections, recovered maps, and end jets and concludes the same actual native construction after a later neck. The finite-family aggregation theorem changes only a common threshold. It does not construct the preceding coherent family.

### Original action status

The displayed result is RecenteredFixedCoefficients. It does not produce RetainedNativeChart or identify the original retained atlas stateLinearization. The original issue #149 action remains Open; the remaining atlas/gauge or full zero-neighbourhood attachment is not accepted by this review.

## Limits of this acceptance

This is acceptance of the focused printed contract for a partial contribution. It does not accept completion of issue #149, the original finite paper-carrier theorem, the coherent-correction construction, or the remaining `RetainedNativeChart.stateLinearization` attachment. A common strict integration build and its full evidence remain a separate check.
