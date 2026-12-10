# Compiler diagnostic repairs after the cb8 check

The genuine scoped run [48437714000](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48437714000)
checked source `cb8cd8c8ff04341417b525e2ba20ead0a77850ad` at PR integration
`2646e61ac09c98c8e9fe4929bbcb54b70e2cb289`. Its Lake build failed with thirteen
owned error headers and two owned deprecation warnings. DensityComparison,
Curvature, WeightedL2, NeckLimit and FamilyContract built in that run. The full
fresh-owned-root stage and exhaustive Audit did not complete.

The complete authenticated connector log, run/artifact identities, hashes and
precise failure scope are preserved in `hosted-cb8/`. A failed artifact and
successful dependency or leaf compilation are not action acceptance.

## Four source repairs

| Source | Compiler problem | Reviewed repair |
| --- | --- | --- |
| EnergyQuadratic | The final two-form application inferred a tangent fibre instead of the fixed ambient model space. | Supply the existing ambient type explicitly as `(W := W)`. |
| CompactImage | The dense-range induction eliminator needs the expected target predicate; the hidden reader representation must not be reduced implicitly. | Use `refine ... ?_` for the existing eliminator and the public `fullBoundedValue_apply` theorem for exact reader readback. |
| Readout | A completeness instance was missing; a neighborhood helper and one old zero-application name were unavailable; reader and product-smul projections were not normalized. | Derive `CompleteSpace F` locally from the existing proper product using `CompleteSpace.fst_of_prod`; prove the closed-strip neighborhood directly; use the public reader equality, generic `zero_apply`, and explicit product projection arguments. Use the established type-transparency elaboration option for opaque real instances. |
| SpliceIntegral | The integral-add rewrites did not match the displayed pointwise lambdas, and two membership aliases were deprecated. | Supply the exact two integrands and translated density arguments; replace the deprecated aliases with their current identical theorem. |

No theorem head, hypothesis, physical map, energy density, phase, endpoint or
quantifier changes. In particular, the Readout completeness proof follows from
an existing hypothesis and adds no generic or paper-level assumption. No linter,
axiom audit, kernel check or compiler gate is disabled.

The root integrator and independent coordination reviewer checked the exact
CompactImage/Readout candidates and the pinned library APIs. EnergyQuadratic was
checked by the independent target reviewer, and SpliceIntegral by the independent
coordination reviewer. The four-pin helper change and complete archived log were
also independently read back and compared byte for byte.

## Retained current scope

These repairs are applied to parent `4b3e1078cea96fcf042d6e6620d13d9c2cdaccde`,
which already contains the stronger same-state Consumer. The Consumer, Audit,
manifest and every other implementation source remain unchanged. The next exact
check still requires twenty implementation roots plus Audit, ninety-one public
heads and eighteen complete contract bodies.

The blueprint remains Open with its original prerequisites. The reviewed
two-input Conditional application may be published only after full compiler,
exhaustive-audit, original-contract and evidence acceptance.
