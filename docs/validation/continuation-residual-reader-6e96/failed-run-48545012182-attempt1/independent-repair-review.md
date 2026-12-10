# Independent review of the second residual-reader compiler repair

**Result: PASS for the exact one-line source repair. The new source has not passed a fresh compiler gate.**

## Source binding

The original proof source is `2321bd20c5d10aebd82d392cdb5025e122598e4d`. The reviewed logical path is `JainFirst/Pairwise/NativeContinuationPreglueReadoutResidualBound.lean`.

| Item | Exact identity |
| --- | --- |
| Original source SHA256 | `28543e7d943377a45b724f55a79eddfca549304b4055f72e95e3c82b469303bb` |
| Repaired source SHA256 | `075a90bbff26936d83f1c5dd3a01396aa72c98e134e0fafcd35a0acf374ef295` |
| Repaired source Git blob | `47379e40d052582f608cb2fca34eaf99b22c0dba` |
| Repaired source size | 19,923 UTF-8 bytes |

The sole insertion is immediately before the documentation and declaration of `exists_uniform_preglueOutputReader_fibre_deriv_bound`:

```lean
set_option linter.unusedSectionVars false in
```

I independently compared the complete original and candidate files. Removing that one insertion reconstructs every original byte. All six public theorem headers, both definition bodies, mathematical proof text, imports, assumptions and existing settings are unchanged. The earlier theorem-local annotation on the ambient-residual theorem remains unchanged.

## Actual compiler evidence

The original run is [48545012182, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48545012182), from orchestration `eecf37fa07d6aae7489bfe2a2cd9237cc741f62c`, with immutable proof checkout `2321bd20c5d10aebd82d392cdb5025e122598e4d`. Its terminal API conclusion is failure.

I independently matched readable artifact `16404809517` to the original API and rehashed its 22,342-byte ZIP, SHA256 `ce0c0cc02f19e64f6403be16a0ebce9b5a59ad772ad01f391844ca1f3cfcb9d5`. All ten indexed members match their recorded sizes and hashes. All three copied source files and the contribution manifest match their immutable Git objects at the original proof commit.

The original incremental log is 42,537 bytes, SHA256 `9e501d3b0ff7571f58714087144c3ec13d7d58bb0557d3a735a873810938a049`. Its sole source diagnostic is the unused-section-variable warning at line 70, naming these automatically included premises of the uniform fibre-derivative bound:

```lean
[FiniteDimensional ℝ F]
[IsManifold I ∞ M]
```

The required-target warning policy consequently rejects the implementation. The final generic “build failed” line is not another source diagnostic. The incremental audit module built and printed the actual contracts, including both premises in this theorem's elaborated type. This is incremental evidence only.

The original summary records status `failed`, exit code `1`, elapsed time `38.164788484573364` seconds, and acceptance `none`. There is no fresh-results receipt in the packet. The summary SHA256 is `b13ec1e230e6392e606d4c42b08c58424d2377ff06911f0f2bf25dd3f73183de`; the exact plan SHA256 is `8a4c98ea6c6738e4115acdfb62c11bef0671d8366c0f451094e48b5ef80e6576`.

## Why the repair preserves the mathematical interface

The annotation suppresses the identified unused-section-variable diagnostic for this one theorem. It retains both existing instances in the public interface. It changes no estimate, carrier, radius, weight, quantifier, coefficient, readout, derivative, or physical residual. It introduces no axiom and changes no proof.

No global warning policy, audit control, contribution manifest, package pin or build driver is relaxed. The new source must still pass the normal three-root fresh gate and the unchanged exhaustive actual-origin audit. That later gate must independently confirm the rendered theorem and definition contracts and their source bindings.

This review was read-only with respect to mathematical source, build state and caches. It ran no Lean compiler and performed no cache restoration. It supplies a precise source-repair review, not fresh proof acceptance; the full continuation action remains Open.
